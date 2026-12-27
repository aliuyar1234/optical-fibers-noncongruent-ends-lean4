module

public import Fiber.Flight
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology
open scoped ENNReal Pointwise

namespace Opt

abbrev X (p : E) := p.1.1
abbrev Y (p : E) := p.1.2
abbrev Z (p : E) := p.2
abbrev pt (x y z : ℝ) : E := ((x,y),z)

def dp (n v : E) : ℝ := X n * X v + Y n * Y v + Z n * Z v

@[fun_prop] theorem continuous_dp {A : Type*} [TopologicalSpace A] {n v : A → E}
    (hn : Continuous n) (hv : Continuous v) : Continuous (fun x => dp (n x) (v x)) :=
  ((hn.fst.fst.mul hv.fst.fst).add (hn.fst.snd.mul hv.fst.snd)).add (hn.snd.mul hv.snd)

@[fun_prop] theorem measurable_dp {A : Type*} [MeasurableSpace A] {n v : A → E}
    (hn : Measurable n) (hv : Measurable v) : Measurable (fun x => dp (n x) (v x)) :=
  ((hn.fst.fst.mul hv.fst.fst).add (hn.fst.snd.mul hv.fst.snd)).add (hn.snd.mul hv.snd)

theorem dp_comm (n v : E) : dp n v = dp v n := by unfold dp; ring

theorem dp_add (n u v : E) : dp n (u + v) = dp n u + dp n v := by
  simp only [dp,X,Y,Z,Prod.fst_add,Prod.snd_add]
  ring

@[simp] theorem dp_neg (n v : E) : dp n (-v) = -dp n v := by
  simp [dp,X,Y,Z]; ring

@[simp] theorem dp_smul (n v : E) (t : ℝ) : dp n (t • v) = t * dp n v := by
  simp [dp,X,Y,Z]; ring

theorem dp_pos {n : E} (hn : n ≠ 0) : 0 < dp n n := by
  rcases n with ⟨⟨x,y⟩,z⟩
  change 0 < x*x+y*y+z*z
  by_contra! h
  have hx : x = 0 := by nlinarith [sq_nonneg y,sq_nonneg z]
  have hy : y = 0 := by nlinarith [sq_nonneg x,sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
  exact hn (by rw [hx,hy,hz]; rfl)

theorem nonzero {v : E} (h : dp v v = 1) : v ≠ 0 := by
  rintro rfl
  norm_num [dp,X,Y,Z] at h

/-- Reversal followed by specular reflection. At a passage, n=0
implements reversal only, so the two reversals cancel. -/
def spin (n v : E) : E := -v + (2 * dp n v / dp n n) • n

@[simp] theorem spin_zero (v : E) : spin 0 v = -v := by simp [spin]

@[fun_prop] theorem measurable_spin {A : Type*} [MeasurableSpace A] {n v : A → E}
    (hn : Measurable n) (hv : Measurable v) : Measurable (fun x => spin (n x) (v x)) := by
  unfold spin
  fun_prop

theorem dp_spin (n v : E) : dp n (spin n v) = dp n v := by
  by_cases hn : n = 0
  · simp [hn,dp,X,Y,Z]
  unfold spin
  rw [dp_add,dp_neg,dp_smul,div_mul_cancel₀ _ (dp_pos hn).ne']
  ring

theorem spin_involutive (n : E) : Involutive (spin n) := by
  intro v
  rw [spin,dp_spin,spin]
  abel

theorem spin_unit (n v : E) : dp (spin n v) (spin n v) = dp v v := by
  by_cases hn : n = 0
  · rw [hn,spin_zero,dp_neg,dp_comm,dp_neg,neg_neg]
  conv_lhs => rhs; rw [spin]
  rw [dp_add,dp_neg,dp_smul,dp_comm (spin n v) n,dp_spin,dp_comm (spin n v) v,spin,dp_add,dp_neg,
    dp_smul,dp_comm v n]
  ring

def spinLinear (n : E) : E →ₗ[ℝ] E where
  toFun := spin n
  map_add' u v := by
    simp only [spin,dp_add,mul_add,add_div,add_smul]
    abel
  map_smul' t v := by
    simp only [spin,dp_smul,RingHom.id_apply,smul_add,smul_neg,smul_smul]
    congr 2
    ring

abbrev J := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : J) 1

def tuple : E ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![X p,Y p,Z p]
  invFun v := pt (v 0) (v 1) (v 2)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

def coord : J ≃ₗ[ℝ] E := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.trans tuple.symm

theorem dp_coord (v : J) : dp (coord v) (coord v) = ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [pow_two]
  rfl

def sphereCoord (v : S) : E := coord v

theorem sphereCoord_measurable : Measurable sphereCoord :=
  coord.toLinearMap.continuous_of_finiteDimensional.measurable.comp measurable_subtypeVal

theorem sphereCoord_unit (v : S) : dp (sphereCoord v) (sphereCoord v) = 1 := by
  rw [sphereCoord,dp_coord,show ‖v.val‖ = 1 by simp]
  norm_num

def omega : Measure E := ((volume : Measure J).toSphere).map sphereCoord

instance : IsFiniteMeasure omega := by unfold omega; infer_instance

theorem omega_unit : ∀ᵐ v ∂omega, dp v v = 1 :=
  (ae_map_iff sphereCoord_measurable.aemeasurable
    (measurableSet_eq_fun (measurable_dp measurable_id measurable_id) measurable_const)).mpr
      (Eventually.of_forall sphereCoord_unit)

theorem omega_ne : ∀ᵐ v ∂omega, v ≠ 0 := omega_unit.mono fun _ h => nonzero h

def orth (n : E) : J ≃ₗᵢ[ℝ] J where
  toFun v := coord.symm (spin n (coord v))
  invFun v := coord.symm (spin n (coord v))
  left_inv v := by simp only [LinearEquiv.apply_symm_apply,spin_involutive n
    (coord v),LinearEquiv.symm_apply_apply]
  right_inv v := by simp only [LinearEquiv.apply_symm_apply,spin_involutive n (coord v),
    LinearEquiv.symm_apply_apply]
  map_add' x y := by
    change coord.symm (spinLinear n (coord (x+y))) = _
    rw [map_add,map_add,map_add]
    rfl
  map_smul' x y := by
    change coord.symm (spinLinear n (coord (x • y))) = _
    rw [map_smul,map_smul,map_smul]
    rfl
  norm_map' v := by
    have h := dp_coord (coord.symm (spin n (coord v)))
    rw [LinearEquiv.apply_symm_apply,spin_unit,dp_coord] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem orth_coord (n : E) (x : J) : coord (orth n x) = spin n (coord x) :=
  coord.apply_symm_apply _

theorem spin_preserving (n : E) : MeasurePreserving (spin n) omega omega := by
  have hm : Measurable (spin n) := measurable_spin measurable_const measurable_id
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs,omega,Measure.map_apply sphereCoord_measurable (hm hs),
    Measure.map_apply sphereCoord_measurable hs,Measure.toSphere_apply' _
      (sphereCoord_measurable (hm hs)),Measure.toSphere_apply' _ (sphereCoord_measurable hs)]
  let A := fun s : Set E => Ioo (0:ℝ) 1 • (Subtype.val '' (sphereCoord ⁻¹' s))
  have eq : A (spin n ⁻¹' s) = (orth n) ⁻¹' A s := by
    ext x
    constructor
    · rintro ⟨t,ht,_,⟨v,hv,rfl⟩,rfl⟩
      change orth n (t • v.val) ∈ A s
      rw [map_smul]
      refine ⟨t,ht,_,⟨⟨orth n v.val, ?_⟩, ?_,rfl⟩,rfl⟩
      · simp
      · change coord (orth n v.val) ∈ s
        rw [orth_coord]
        exact hv
    · intro hx
      obtain ⟨t,ht,_,⟨v,hv,rfl⟩,he⟩ := (show orth n x ∈ A s from hx)
      have hh := congrArg (orth n).symm he
      rw [map_smul, LinearIsometryEquiv.symm_apply_apply] at hh
      refine ⟨t,ht,_,⟨⟨(orth n).symm v.val,?_⟩,?_,rfl⟩,hh⟩
      · simp
      · change spin n (coord ((orth n).symm v.val)) ∈ s
        rw [← orth_coord,LinearIsometryEquiv.apply_symm_apply]
        exact hv
  change _ * volume (A (spin n ⁻¹' s)) = _ * volume (A s)
  rw [eq,(orth n).measurePreserving.measure_preimage_emb
    (orth n).toHomeomorph.measurableEmbedding]

theorem neg_preserving : MeasurePreserving (fun v : E => -v) omega omega := by
  simpa only [funext spin_zero] using spin_preserving 0

def functional (n : E) : J →ₗ[ℝ] ℝ where
  toFun x := dp n (coord x)
  map_add' _ _ := by rw [map_add,dp_add]
  map_smul' _ _ := by rw [map_smul,dp_smul]; rfl

theorem omega_orthogonal {n : E} (hn : n ≠ 0) : ∀ᵐ v ∂omega, dp n v ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  have hm : MeasurableSet {v | dp n v = 0} :=
    measurableSet_eq_fun (measurable_dp measurable_const measurable_id) measurable_const
  rw [omega,Measure.map_apply sphereCoord_measurable hm,
    Measure.toSphere_apply' _ (sphereCoord_measurable hm)]
  have hker : LinearMap.ker (functional n) ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h
    have hh : functional n (coord.symm n) = 0 := by rw [h]; rfl
    change dp n (coord (coord.symm n)) = 0 at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    exact (dp_pos hn).ne' hh
  suffices hh : volume (Ioo (0:ℝ) 1 • (Subtype.val ''
      (sphereCoord ⁻¹' {v | dp n v = 0}))) = 0 by rw [hh,mul_zero]
  apply measure_mono_null _ (Measure.addHaar_submodule _ _ hker)
  rintro _ ⟨a,_,_,⟨w,hw,rfl⟩,rfl⟩
  change dp n (coord (a • w.val)) = 0
  rw [map_smul,dp_smul,show dp n (coord w.val) = 0 from hw,mul_zero]

end Opt
