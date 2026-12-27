module

public import Fiber.Transfer
public import Fiber.Area
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real Metric
open scoped ENNReal

namespace Opt

def pipe (i : Bool) (x : ℝ × ℂ) : E :=
  pt (axis i + (major i + x.2.re)*cos x.1) (sgn i * ((major i + x.2.re)*sin x.1)) x.2.im

theorem pipe_cont (i : Bool) : Continuous (pipe i) := by
  unfold pipe pt
  fun_prop

theorem pipe_eq (i : Bool) :
    pipe i '' (Ioo 0 π ×ˢ ball (0:ℂ) (minor i)) = cell i := by
  ext p
  constructor
  · rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    have hh : ‖z‖ < minor i := by simpa [mem_ball] using hz
    have hr : 0 < major i + z.re := by
      have h := Complex.abs_re_le_norm z
      have h' : minor i < major i := by cases i <;> norm_num [minor,major]
      linarith [neg_le_abs z.re]
    have he : rad i (pipe i (t,z)) = major i + z.re := by
      change √((axis i + (major i + z.re)*cos t - axis i)^2 +
        (sgn i*((major i + z.re)*sin t))^2) = _
      rw [add_sub_cancel_left,mul_pow,mul_pow,sgn_sq,one_mul,mul_pow,← mul_add,
        cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr.le]
    constructor
    · change 0 < sgn i * (sgn i * ((major i + z.re)*sin t))
      rw [← mul_assoc,← sq,sgn_sq,one_mul]
      exact mul_pos hr (sin_pos_of_mem_Ioo ht)
    · unfold level
      rw [he,add_sub_cancel_left]
      have hsq := (sq_lt_sq₀ (norm_nonneg z) (minor_pos _).le).mpr hh
      rw [Complex.sq_norm,Complex.normSq_apply] at hsq
      change z.re^2 + z.im^2 - minor i^2 < 0
      linarith
  · intro hp
    have hr := rad_pos hp.2.le
    have ha : rad i p ^ 2 = (X p - axis i)^2 + (sgn i * Y p)^2 := by
      rw [mul_pow,sgn_sq,one_mul,rad_sq]
    obtain ⟨a,h1,hx,hy⟩ := polar_upper hr ha hp.1
    let z : ℂ := ⟨rad i p-major i, Z p⟩
    have hz : z ∈ ball (0:ℂ) (minor i) := by
      rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) (minor_pos i).le,
        Complex.sq_norm,Complex.normSq_apply,← pow_two,← pow_two]
      exact sub_neg.mp hp.2
    have he : major i + z.re = rad i p := by change _ + (_ - _) = _; ring
    refine ⟨(a,z),⟨h1,hz⟩,Prod.ext (Prod.ext ?_ ?_) rfl⟩
    · change axis i + (major i+z.re)*cos a = X p
      rw [he,hx]
      ring
    · change sgn i * ((major i+z.re)*sin a) = Y p
      rw [he,hy,← mul_assoc,← sq,sgn_sq,one_mul]

theorem cell_connected (i : Bool) : IsPathConnected (cell i) := by
  rw [← pipe_eq]
  have h1 := (convex_Ioo (𝕜 := ℝ) 0 π).isPathConnected (nonempty_Ioo.mpr pi_pos)
  have h2 := (convex_ball (0:ℂ) (minor i)).isPathConnected
    ⟨0,mem_ball_self (minor_pos i)⟩
  exact (h1.prod h2).image (pipe_cont i)

theorem gate_subset (i : Bool) : gate ⊆ closure (cell i) := by
  intro p h
  have he : level i p < 0 := by
    cases i
    · exact h.2
    · exact nesting h.2.le
  let v : E := pt 0 (sgn i) 0
  have hv : 0 < sgn i * Y v := by
    change 0 < sgn i * sgn i
    rw [← sq,sgn_sq]
    exact one_pos
  exact mem_closure_of_tendsto (line_start p v)
    ((plane_start h.1 hv).and (position_inside (v := v) he))

theorem center_gate : pt 10 0 0 ∈ gate := by
  refine ⟨rfl,?_⟩
  rw [(right_levels (p := pt 10 0 0) rfl (by norm_num [X,pt])).2]
  norm_num [X,Z,pt]

theorem body_connected : IsPathConnected (interior V) := by
  have h (i : Bool) : IsPreconnected (cell i ∪ gate) :=
    (cell_connected i).isConnected.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (gate_subset i))
  rw [← isOpen_interior.isConnected_iff_isPathConnected,interior_V]
  refine ⟨⟨_,Or.inr center_gate⟩,?_⟩
  have hu := IsPreconnected.union (pt 10 0 0) (Or.inr center_gate) (Or.inr center_gate)
    (h true) (h false)
  unfold U
  rwa [union_assoc,← union_assoc gate,union_comm gate,union_assoc,union_self,← union_assoc] at hu

theorem positive_V : 0 < (volume : Measure E) V := by
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume body_connected.nonempty)
    (measure_mono interior_subset)

theorem positive_sky : 0 < sky inbound := by
  have hopen : IsOpen inbound := isOpen_lt continuous_const
    ((coord.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtypeVal).fst.snd)
  let v : J := coord.symm ey
  have hv : v ∈ S := by
    have h : ‖v‖ ^ 2 = 1 := by
      unfold v
      rw [← dp_coord,LinearEquiv.apply_symm_apply,dp_ey]
      rfl
    rw [Metric.mem_sphere,dist_zero_right]
    exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by rwa [one_pow])
  have hi : (⟨v,hv⟩ : S) ∈ inbound := by
    change 0 < Y (coord (coord.symm ey))
    rw [LinearEquiv.apply_symm_apply]
    exact one_pos
  unfold sky
  exact hopen.measure_pos _ ⟨_,hi⟩

theorem positive_enter (i : Bool) : 0 < enterMeasure i univ := by
  rw [enterMeasure,← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    port_area]
  exact CanonicallyOrderedAdd.mul_pos.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity),positive_sky⟩

theorem full_sheets (i : Bool) :
    torus i '' (Icc 0 π ×ˢ Ioc (-π) π) = sheet i := by
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨?_,torus_level _ _⟩
    rw [torus_side]
    exact mul_nonneg (tubeR_pos _ _).le (sin_nonneg_of_nonneg_of_le_pi hu.1.1 hu.1.2)
  · intro hp
    rcases hp.1.eq_or_lt with he|hl
    · have hy : Y p = 0 := by cases i <;> simpa [sgn] using he.symm
      have hx := rad_plane hy i
      have hb : minor i ^ 2 = (rad i p-major i)^2+Z p^2 := (sub_eq_zero.mp hp.2).symm
      obtain ⟨b,hb,hb',hz⟩ := polar_exists (minor_pos i) hb
      have hr : tubeR i b = rad i p := by unfold tubeR; rw [hb']; ring
      rcases le_total (axis i) (X p) with hl|hr'
      · refine ⟨(0,b),⟨⟨le_rfl,pi_pos.le⟩,hb⟩,Prod.ext (Prod.ext ?_ ?_) hz⟩
        · change axis i + tubeR i b * cos 0 = X p
          rw [hr,hx,abs_of_nonneg (sub_nonneg.mpr hl),cos_zero]
          ring
        · change sgn i * (tubeR i b * sin 0) = Y p
          rw [sin_zero,mul_zero,mul_zero,hy]
      · refine ⟨(π,b),⟨⟨pi_pos.le,le_rfl⟩,hb⟩,Prod.ext (Prod.ext ?_ ?_) hz⟩
        · change axis i + tubeR i b * cos π = X p
          rw [hr,hx,abs_of_nonpos (sub_nonpos.mpr hr'),cos_pi]
          ring
        · change sgn i * (tubeR i b * sin π) = Y p
          rw [sin_pi,mul_zero,mul_zero,hy]
    · obtain ⟨u,hu,rfl⟩ := torus_onto (p := p) (i := i) ⟨hl,hp.2⟩
      exact ⟨u,⟨⟨hu.1.1.le,hu.1.2.le⟩,hu.2⟩,rfl⟩

theorem sheet_connected (i : Bool) : IsPathConnected (sheet i) := by
  rw [← full_sheets]
  have h1 := (convex_Icc (𝕜 := ℝ) 0 π).isPathConnected ⟨0,le_rfl,pi_pos.le⟩
  have h2 := (convex_Ioc (𝕜 := ℝ) (-π) π).isPathConnected ⟨0,neg_lt_zero.mpr pi_pos,pi_pos.le⟩
  exact (h1.prod h2).image (torus_smooth i).continuous

end Opt
