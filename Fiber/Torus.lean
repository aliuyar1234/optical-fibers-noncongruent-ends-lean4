module

public import Fiber.Body
public import Fiber.Charts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def angles : Set D := Ioo 0 π ×ˢ Ioc (-π) π

def tubeR (i : Bool) (t : ℝ) : ℝ := major i + minor i * cos t
def torus (i : Bool) (u : D) : E :=
  pt (axis i + tubeR i u.2 * cos u.1) (sgn i * (tubeR i u.2 * sin u.1))
    (minor i * sin u.2)

theorem tubeR_pos (i : Bool) (t : ℝ) : 0 < tubeR i t := by
  cases i <;> norm_num [tubeR,major,minor] <;> linarith [neg_one_le_cos t]

theorem torus_smooth (i : Bool) : ContDiff ℝ ⊤ (torus i) := by
  unfold torus pt tubeR
  fun_prop

theorem torus_rad (i : Bool) (u : D) : rad i (torus i u) = tubeR i u.2 := by
  change √((axis i + tubeR i u.2 * cos u.1 - axis i)^2 +
    (sgn i * (tubeR i u.2 * sin u.1))^2) = _
  rw [add_sub_cancel_left,mul_pow,mul_pow,sgn_sq,one_mul,mul_pow,
    ← mul_add,cos_sq_add_sin_sq,mul_one,Real.sqrt_sq (tubeR_pos _ _).le]

theorem torus_level (i : Bool) (u : D) : level i (torus i u) = 0 := by
  unfold level
  rw [torus_rad]
  change (major i + minor i * cos u.2 - major i)^2 +
    (minor i * sin u.2)^2 - minor i^2 = 0
  rw [add_sub_cancel_left,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sub_self]

theorem torus_side (i : Bool) (u : D) :
    sgn i * Y (torus i u) = tubeR i u.2 * sin u.1 := by
  change sgn i * (sgn i * _) = _
  rw [← mul_assoc,← sq,sgn_sq,one_mul]

theorem torus_wall (i : Bool) {u : D} (h : u ∈ angles) : torus i u ∈ wall i := by
  refine ⟨?_,torus_level _ _⟩
  rw [torus_side]
  exact mul_pos (tubeR_pos _ _) (sin_pos_of_mem_Ioo h.1)

theorem polar_exists {x y r : ℝ} (hr : 0 < r) (h : r^2 = x^2+y^2) :
    ∃ t ∈ Ioc (-π) π, r*cos t = x ∧ r*sin t = y := by
  let z : ℂ := x + y * Complex.I
  have he : ‖z‖ = r := by
    rw [Complex.norm_def,Complex.normSq_add_mul_I,← h,Real.sqrt_sq hr.le]
  refine ⟨z.arg,Complex.arg_mem_Ioc z,?_,?_⟩
  · rw [← he,Complex.norm_mul_cos_arg]
    simp [z]
  · rw [← he,Complex.norm_mul_sin_arg]
    simp [z]

theorem circle_inj {a b : ℝ} (ha : a ∈ Ioc (-π) π) (hb : b ∈ Ioc (-π) π)
    (hc : cos a = cos b) (hs : sin a = sin b) : a = b := by
  have eq := Real.Angle.cos_sin_inj hc hs
  rw [← Real.Angle.toReal_coe_eq_self_iff.mpr ha,eq,Real.Angle.toReal_coe_eq_self_iff.mpr hb]

theorem polar_upper {x y r : ℝ} (hr : 0 < r) (h : r^2 = x^2+y^2) (hy : 0 < y) :
    ∃ t ∈ Ioo 0 π, r*cos t = x ∧ r*sin t = y := by
  obtain ⟨t,ht,hx,he⟩ := polar_exists hr h
  have hs : 0 < sin t := pos_of_mul_pos_right (he.symm ▸ hy) hr.le
  refine ⟨t,⟨?_,?_⟩,hx,he⟩
  · rcases lt_trichotomy t 0 with h|h|h
    · exact (hs.not_ge (sin_neg_of_neg_of_neg_pi_lt h ht.1).le).elim
    · rw [h,sin_zero] at hs
      exact hs.false.elim
    · exact h
  · exact lt_of_le_of_ne ht.2 (fun he => by rw [he,sin_pi] at hs; exact hs.false)

theorem torus_onto {i : Bool} {p : E} (h : p ∈ wall i) : p ∈ torus i '' angles := by
  have hr := rad_pos h.2.le
  have ha : rad i p ^ 2 = (X p - axis i)^2 + (sgn i * Y p)^2 := by
    rw [mul_pow,sgn_sq,one_mul,rad_sq]
  obtain ⟨a,h1,hx,hy⟩ := polar_upper hr ha h.1
  have hb : minor i ^ 2 = (rad i p - major i)^2 + Z p^2 :=
    (sub_eq_zero.mp h.2).symm
  obtain ⟨b,h2,hb,hz⟩ := polar_exists (minor_pos i) hb
  have he : tubeR i b = rad i p := by unfold tubeR; rw [hb]; ring
  refine ⟨(a,b),⟨h1,h2⟩,?_⟩
  apply Prod.ext (Prod.ext _ _) hz
  · change axis i + tubeR i b * cos a = X p
    rw [he,hx]
    ring
  · change sgn i * (tubeR i b * sin a) = Y p
    rw [he,hy,← mul_assoc,← sq,sgn_sq,one_mul]

theorem torus_inj (i : Bool) : InjOn (torus i) angles := by
  intro u hu v hv e
  have er := congrArg (rad i) e
  rw [torus_rad,torus_rad] at er
  have ex := congrArg X e
  have ez := congrArg Z e
  change axis i + tubeR i u.2*cos u.1 = axis i + tubeR i v.2*cos v.1 at ex
  change minor i*sin u.2 = minor i*sin v.2 at ez
  rw [er] at ex
  apply Prod.ext
  · exact injOn_cos ⟨hu.1.1.le,hu.1.2.le⟩ ⟨hv.1.1.le,hv.1.2.le⟩
      (mul_left_cancel₀ (tubeR_pos _ _).ne' (add_left_cancel ex))
  · exact circle_inj hu.2 hv.2
      (mul_left_cancel₀ (minor_pos i).ne' (add_left_cancel er))
      (mul_left_cancel₀ (minor_pos i).ne' ez)

theorem det3 (A : E →L[ℝ] E) :
    A.det =
      let a := A (pt 1 0 0)
      let b := A (pt 0 1 0)
      let c := A (pt 0 0 1)
      X a * Y b * Z c - X a * Y c * Z b - X b * Y a * Z c +
        X b * Y c * Z a + X c * Y a * Z b - X c * Y b * Z a := by
  let B := Module.Basis.ofEquivFun tuple
  have coordB (i j : Fin 3) : tuple (B i) j = if j = i then 1 else 0 := by
    rw [← Module.Basis.ofEquivFun_repr_apply]
    change B.repr (B i) j = _
    rw [Module.Basis.repr_self,Finsupp.single_apply]
  have e0 : B 0 = pt 1 0 0 := by
    apply tuple.injective
    ext j
    rw [coordB]
    fin_cases j <;> rfl
  have e1 : B 1 = pt 0 1 0 := by
    apply tuple.injective
    ext j
    rw [coordB]
    fin_cases j <;> rfl
  have e2 : B 2 = pt 0 0 1 := by
    apply tuple.injective
    ext j
    rw [coordB]
    fin_cases j <;> rfl
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix B,Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply,e0,e1,e2,B,Module.Basis.ofEquivFun_repr_apply]
  rfl

end Opt
