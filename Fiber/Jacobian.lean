module

public import Fiber.Torus
public import Fiber.Boundary

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

abbrev dx : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
abbrev dy : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
abbrev dz : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ D ℝ

theorem D_X (p : E) : HasFDerivAt X dx p :=
  hasFDerivAt_fst.comp p hasFDerivAt_fst
theorem D_Y (p : E) : HasFDerivAt Y dy p :=
  hasFDerivAt_snd.comp p hasFDerivAt_fst
theorem D_Z (p : E) : HasFDerivAt Z dz p := hasFDerivAt_snd

theorem plate_det (v x : E) :
    ∃ A : E →L[ℝ] E, HasFDerivAt (tube plate v) A x ∧ |A.det| = |dp ey v| := by
  have ha := (D_X x).add ((D_Z x).mul_const (X v))
  have hb := ((D_Z x).mul_const (Y v)).const_add 0
  have hc := (D_Y x).add ((D_Z x).mul_const (Z v))
  refine ⟨_,(ha.prodMk hb).prodMk hc,?_⟩
  rw [det3,dp_ey]
  simp [X,Y,Z,pt,dx,dy,dz]

theorem torus_normal (i : Bool) (u : D) :
    normal i (torus i u) =
      pt (minor i * cos u.2 * cos u.1) (sgn i * (minor i * cos u.2 * sin u.1))
        (minor i * sin u.2) := by
  unfold normal
  rw [torus_rad]
  have hr := tubeR_pos i u.2
  have he : tubeR i u.2 - major i = minor i * cos u.2 := by unfold tubeR; ring
  rw [he]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change minor i * cos u.2 * (axis i + tubeR i u.2 * cos u.1 - axis i) /
      tubeR i u.2 = minor i * cos u.2 * cos u.1
    rw [add_sub_cancel_left]
    field_simp
  · change minor i * cos u.2 * (sgn i * (tubeR i u.2 * sin u.1)) /
      tubeR i u.2 = sgn i * (minor i * cos u.2 * sin u.1)
    field_simp

theorem torus_det (i : Bool) (v x : E) :
    ∃ A : E →L[ℝ] E, HasFDerivAt (tube (torus i) v) A x ∧
      |A.det| = |dp (areaVec i (torus i x.1)) v| := by
  have hr := ((D_Y x).cos.const_mul (minor i)).const_add (major i)
  have ha := ((hr.mul (D_X x).cos).const_add (axis i)).add ((D_Z x).mul_const (X v))
  have hb := ((hr.mul (D_X x).sin).const_mul (sgn i)).add ((D_Z x).mul_const (Y v))
  have hc := ((D_Y x).sin.const_mul (minor i)).add ((D_Z x).mul_const (Z v))
  refine ⟨_,(ha.prodMk hb).prodMk hc,?_⟩
  rw [det3,areaVec,torus_normal,torus_rad,dp_comm,dp_smul]
  have hε : |sgn i| = 1 := by cases i <;> norm_num [sgn]
  conv_rhs => rw [← one_mul (|_|),← hε,← abs_mul]
  congr 1
  simp [X,Y,Z,pt,dx,dy,dz,dp,tubeR]
  linear_combination
    sgn i * (major i + minor i * cos x.1.2) * minor i * sin x.1.2 * v.2 *
      (sin_sq_add_cos_sq x.1.1) -
    (major i + minor i * cos x.1.2) * minor i * cos x.1.2 * sin x.1.1 * v.1.2 *
      (sgn_sq i)

end Opt
