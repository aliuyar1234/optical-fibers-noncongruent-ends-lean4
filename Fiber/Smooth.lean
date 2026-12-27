module

public import Fiber.Connected
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

/-- An invertible derivative produces local smooth coordinates. All
functions used here are polynomial, so the stronger analytic order works. -/
theorem chart_of_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [CompleteSpace F] {f : F → F} {p : F} {A : F →L[ℝ] F}
    (hs : ContDiff ℝ ⊤ f) (hd : HasFDerivAt f A p)
    (hinj : ∀ v, A v = 0 → v = 0) :
    ∃ e : OpenPartialHomeomorph F F, (⇑e : F → F) = f ∧ p ∈ e.source ∧
        ContDiffAt ℝ ⊤ (⇑e.symm) (e p) := by
  have hm : Injective A.toLinearMap := (injective_iff_map_eq_zero _).mpr hinj
  let L := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hm,LinearMap.injective_iff_surjective.mp hm⟩).toContinuousLinearEquiv
  have he : HasFDerivAt f (L : F →L[ℝ] F) p := hd
  have h0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hs.contDiffAt.toOpenPartialHomeomorph f he h0,rfl,
    hs.contDiffAt.mem_toOpenPartialHomeomorph_source he h0,hs.contDiffAt.to_localInverse he h0⟩

theorem poly_grad {i : Bool} {p : E} (h : level i p = 0) (v : E) :
    fderiv ℝ (poly i) p v = 8*major i*rad i p*dp (normal i p) v := by
  have hc : HasDerivAt (line p v) v 0 := by
    have hc := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    rw [one_smul] at hc
    exact hc
  have hd : HasFDerivAt (poly i) (fderiv ℝ (poly i) p) (line p v 0) := by
    rw [line_zero]
    exact ((poly_smooth i).differentiable (by simp) _).hasFDerivAt
  exact (hd.comp_hasDerivAt 0 hc).unique (poly_deriv h v)

theorem sheet_closed (i : Bool) : IsClosed (sheet i) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_fst.snd)).inter
    (isClosed_eq (level_cont i) continuous_const)

/-- These are ambient charts, straightening the entire reflecting surface
to a plane in the interior, and to a closed half-plane at the rim. -/
def wallChart (p : E) : Prop :=
  ∃ e : OpenPartialHomeomorph E E, p ∈ e.source ∧ ContDiff ℝ ⊤ (⇑e) ∧
    ContDiffAt ℝ ⊤ (⇑e.symm) (e p) ∧ (X (e p) = 0 ↔ Y p = 0) ∧
    ∀ᶠ q in 𝓝 p, q ∈ sheet true ∪ sheet false ↔ 0 ≤ X (e q) ∧ Z (e q) = 0

theorem near_sheet {i : Bool} {p : E} (h : p ∈ sheet i) :
    ∀ᶠ q in 𝓝 p, q ∈ sheet true ∪ sheet false ↔ q ∈ sheet i := by
  cases i
  · have hn := disjoint_right.mp wall_separation h
    filter_upwards [(sheet_closed true).isOpen_compl.eventually_mem hn] with q hq
    exact or_iff_right hq
  · have hn := disjoint_left.mp wall_separation h
    filter_upwards [(sheet_closed false).isOpen_compl.eventually_mem hn] with q hq
    exact or_iff_left hq

theorem chart_build {i : Bool} {p : E} (h : p ∈ sheet i)
    {f g : E → ℝ} {a b : E →L[ℝ] ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (dfa : HasFDerivAt f a p) (dgb : HasFDerivAt g b p)
    (he : f p = sgn i * Y p)
    (he' : ∀ᶠ q in 𝓝 p, 0 ≤ sgn i * Y q ↔ 0 ≤ f q)
    (hk : ∀ v : E, a v = 0 → b v = 0 → dp (normal i p) v = 0 → v = 0) :
    wallChart p := by
  let H := fun q => pt (f q) (g q) (poly i q)
  have hc : ContDiff ℝ ⊤ H := (hf.prodMk hg).prodMk (poly_smooth i)
  have hd := (dfa.prodMk dgb).prodMk
    (((poly_smooth i).differentiable (by simp) p).hasFDerivAt)
  have hi : ∀ v, (a.prod b).prod (fderiv ℝ (poly i) p) v = 0 → v = 0 := by
    intro v hv
    have hh : fderiv ℝ (poly i) p v = 0 := congrArg Z hv
    rw [poly_grad h.2] at hh
    have hm : 0 < 8 * major i * rad i p :=
      mul_pos (mul_pos (by norm_num) (major_pos _)) (rad_pos h.2.le)
    exact hk v (congrArg X hv) (congrArg Y hv) ((mul_eq_zero.mp hh).resolve_left hm.ne')
  obtain ⟨e,heq,hp,hs⟩ := chart_of_derivative hc hd hi
  refine ⟨e,hp,by rw [heq]; exact hc,hs,?_,?_⟩
  · rw [heq]
    change f p = 0 ↔ _
    rw [he,mul_eq_zero,or_iff_right (show sgn i ≠ 0 by cases i <;> norm_num [sgn])]
  · filter_upwards [near_sheet h,he'] with q hq hy
    rw [heq,hq]
    change (0 ≤ sgn i * Y q ∧ level i q = 0) ↔ 0 ≤ f q ∧ poly i q = 0
    rw [hy,(poly_sign i q).2.1]

theorem wall_chart_at {i : Bool} {p : E} (h : p ∈ sheet i) : wallChart p := by
  have hs : sgn i ≠ 0 := by cases i <;> norm_num [sgn]
  have hy : ContDiff ℝ ⊤ (fun q : E => sgn i * Y q) := by unfold Y; fun_prop
  have hx : ContDiff ℝ ⊤ X := by unfold X; fun_prop
  have hz : ContDiff ℝ ⊤ Z := by unfold Z; fun_prop
  by_cases hn : X (normal i p) = 0
  · by_cases hm : Z (normal i p) = 0
    · have hny : Y (normal i p) ≠ 0 := by
        intro he
        have hh := normal_good h.2
        simp only [dp,hn,hm,he,mul_zero,add_zero,lt_self_iff_false] at hh
      have hp : Y p ≠ 0 := fun h' => hny (normal_plane h' _)
      have hh := lt_of_le_of_ne h.1 (mul_ne_zero hs hp).symm
      let g := fun q => X q + (sgn i * Y p - X p)
      have hg : ContDiff ℝ ⊤ g := hx.add contDiff_const
      have he : g p = sgn i * Y p := by unfold g; ring
      refine chart_build h hg hz ((D_X p).add_const _) (D_Z p) he ?_ ?_
      · filter_upwards [(isOpen_lt continuous_const hy.continuous).eventually_mem hh,
          (isOpen_lt continuous_const hg.continuous).eventually_mem
            (show 0 < g p by rw [he]; exact hh)] with q h1 h2
        exact iff_of_true (le_of_lt h1) (le_of_lt h2)
      · intro v hv1 hv2 hv3
        have hx' : X v = 0 := hv1
        have hz' : Z v = 0 := hv2
        rw [dp,hx',hz',mul_zero,mul_zero,zero_add,add_zero] at hv3
        exact Prod.ext (Prod.ext hx' ((mul_eq_zero.mp hv3).resolve_left hny)) hz'
    · refine chart_build h hy hx ((D_Y p).const_mul _) (D_X p) rfl
        (Eventually.of_forall fun _ => Iff.rfl) ?_
      intro v hv1 hv2 hv3
      have hy' : Y v = 0 := (mul_eq_zero.mp (show sgn i * Y v = 0 from hv1)).resolve_left hs
      have hx' : X v = 0 := hv2
      rw [dp,hx',hy',mul_zero,mul_zero,zero_add,zero_add] at hv3
      exact Prod.ext (Prod.ext hx' hy') ((mul_eq_zero.mp hv3).resolve_left hm)
  · refine chart_build h hy hz ((D_Y p).const_mul _) (D_Z p) rfl
      (Eventually.of_forall fun _ => Iff.rfl) ?_
    intro v hv1 hv2 hv3
    have hy' : Y v = 0 := (mul_eq_zero.mp (show sgn i * Y v = 0 from hv1)).resolve_left hs
    have hz' : Z v = 0 := hv2
    rw [dp,hy',hz',mul_zero,mul_zero,add_zero,add_zero] at hv3
    exact Prod.ext (Prod.ext ((mul_eq_zero.mp hv3).resolve_left hn) hy') hz'

end Opt
