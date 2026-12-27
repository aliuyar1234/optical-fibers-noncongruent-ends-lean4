module

public import Fiber.Ports
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real Metric
open scoped ENNReal

namespace Opt

def bigCenter (i : Bool) : ℝ := if i then 10 else -10
def smallCenter (i : Bool) : ℝ := if i then 10 else -8

theorem center_bound (i : Bool) : dist (smallCenter i : ℂ) (bigCenter i) ≤ 2 := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  cases i <;> norm_num [smallCenter,bigCenter]

theorem square_dist (z : ℂ) (a : ℝ) :
    dist z (a : ℂ) ^ 2 = (z.re-a)^2+z.im^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem complex_port (i : Bool) :
    Complex.measurableEquivRealProd ⁻¹' port i =
      closedBall (bigCenter i : ℂ) 4 \ ball (smallCenter i : ℂ) 1 := by
  ext z
  change ((z.re-bigCenter i)^2 + z.im^2 ≤ 16 ∧
    1 ≤ (z.re-smallCenter i)^2 + z.im^2) ↔ _
  rw [← square_dist,← square_dist,Set.mem_sdiff,mem_closedBall,mem_ball,not_lt]
  rw [← sq_le_sq₀ (dist_nonneg (x := z) (y := (bigCenter i : ℂ))) (by norm_num : (0:ℝ) ≤ 4),
    ← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (dist_nonneg (x := z) (y := (smallCenter i : ℂ)))]
  norm_num

theorem gap {z : ℂ} {i : Bool} (h : dist z (smallCenter i : ℂ) ≤ 3/2) :
    dist z (bigCenter i : ℂ) < 4 :=
  (dist_triangle z (smallCenter i) (bigCenter i)).trans_lt (by linarith [center_bound i])

theorem port_area (i : Bool) : (volume : Measure D) (port i) = ENNReal.ofReal (15 * π) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage
    (port_meas i).nullMeasurableSet,complex_port]
  have h : ball (smallCenter i : ℂ) 1 ⊆ closedBall (bigCenter i : ℂ) 4 := by
    intro z hz
    exact mem_closedBall.mpr (gap ((mem_ball.mp hz).le.trans (by norm_num))).le
  rw [measure_sdiff h measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall,Complex.volume_ball]
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_pow (by norm_num :
    (0:ℝ) ≤ 1),← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

theorem sphere_sub (a b : ℂ) (h : dist b a ≤ 2) :
    sphere b 1 ⊆ closedBall a 4 \ ball b 1 := by
  intro x hx
  rw [mem_sphere] at hx
  rw [Set.mem_sdiff,mem_closedBall,mem_ball]
  constructor <;> linarith [dist_triangle x b a]

theorem reach_inner (a b x : ℂ) (h : dist b a ≤ 2)
    (hx : x ∈ closedBall a 4 \ ball b 1) :
    ∃ y ∈ sphere b 1, JoinedIn (closedBall a 4 \ ball b 1) x y := by
  have ha := hx.1
  have hb : 1 ≤ ‖x-b‖ := by simpa [mem_ball,dist_eq_norm] using hx.2
  have hpos : 0 < ‖x-b‖ := one_pos.trans_le hb
  let c := ‖x-b‖⁻¹
  let y := b + c • (x-b)
  have he : y - b = c • (x-b) := add_sub_cancel_left _ _
  have hc : 0 < c := inv_pos.mpr hpos
  have hy : y ∈ sphere b 1 := by
    rw [mem_sphere,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ hpos.ne'
  refine ⟨y,hy,JoinedIn.of_segment_subset ?_⟩
  have hseg := (convex_closedBall a 4).segment_subset ha (sphere_sub a b h hy).1
  intro z hz
  refine ⟨hseg hz,?_⟩
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  have hu : s • x + t • y - b = (s+t*c) • (x-b) := by
    rw [add_smul,mul_smul,← he,smul_sub,smul_sub]
    have eq : s • b + t • b = b := by rw [← add_smul,hst,one_smul]
    rw [← add_sub_add_comm,eq]
  rw [mem_ball,dist_eq_norm,hu,norm_smul,Real.norm_of_nonneg
    (add_nonneg hs (mul_nonneg ht hc.le)),add_mul,mul_assoc]
  have eq : c * ‖x-b‖ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [eq,mul_one]
  exact not_lt_of_ge (by nlinarith)

theorem port_connected (i : Bool) : IsPathConnected (port i) := by
  let a : ℂ := bigCenter i
  let b : ℂ := smallCenter i
  have h : dist b a ≤ 2 := center_bound i
  have hs : IsPathConnected (sphere b 1) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ zero_le_one
  have ht : IsPathConnected (closedBall a 4 \ ball b 1) := by
    apply isPathConnected_iff.mpr
    refine ⟨hs.nonempty.mono (sphere_sub _ _ h),?_⟩
    intro x hx y hy
    obtain ⟨u,hu,hxu⟩ := reach_inner a b x h hx
    obtain ⟨v,hv,hyv⟩ := reach_inner a b y h hy
    exact hxu.trans (((hs.joinedIn u hu v hv).mono (sphere_sub a b h)).trans hyv.symm)
  rw [← Complex.measurableEquivRealProd.surjective.image_preimage (port i),complex_port]
  exact ht.image Complex.equivRealProdCLM.continuous

end Opt
