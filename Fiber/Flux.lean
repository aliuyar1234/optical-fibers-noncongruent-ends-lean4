module

public import Fiber.Charts

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology
open scoped ENNReal

namespace Opt

def reverse (w : Phase) : Phase := (w.1,-w.2)
def scatter (B : E → E) (w : Phase) : Phase := (w.1,spin (B w.1) w.2)

theorem measurable_scatter {B : E → E} (hB : Measurable B) : Measurable (scatter B) :=
  measurable_fst.prodMk (measurable_spin (hB.comp measurable_fst) measurable_snd)

/-- At each position the velocity transformation is an orthogonal involution. -/
theorem scatter_preserving (σ : Measure E) [IsFiniteMeasure σ]
    {B : E → E} (hB : Measurable B) :
    MeasurePreserving (scatter B) (σ.prod omega) (σ.prod omega) := by
  refine ⟨measurable_scatter hB, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_scatter hB),lintegral_prod _
    (show Measurable (fun x => f (scatter B x)) from hf.comp (measurable_scatter hB)).aemeasurable,lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun p =>
    (spin_preserving (B p)).lintegral_comp (hf.comp (measurable_const.prodMk measurable_id)))

theorem reweight {μ : Measure Phase} {T : Phase → Phase}
    (hT : MeasurePreserving T μ μ) {h : Phase → ℝ≥0∞}
    (hm : Measurable h) (he : ∀ᵐ w ∂μ, h (T w) = h w) :
    MeasurePreserving T (μ.withDensity h) (μ.withDensity h) := by
  refine ⟨hT.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hT.measurable,lintegral_withDensity_eq_lintegral_mul _
      hm (show Measurable (fun x => f (T x)) from hf.comp hT.measurable),lintegral_withDensity_eq_lintegral_mul _ hm hf,
    ← hT.lintegral_comp (hm.mul hf)]
  exact lintegral_congr_ae (he.mono fun w hw => by simp only [Pi.mul_apply,hw])

namespace Room

variable (R : Room)

def bulk : Measure Phase := ((volume : Measure E).restrict R.U).prod omega

theorem reverse_preserving : MeasurePreserving reverse R.bulk R.bulk :=
  (MeasurePreserving.id _).prod neg_preserving

def duration (w : Phase) : ℝ≥0∞ := ENNReal.ofReal (R.time w)

def cosine (N : E → E) (w : Phase) : ℝ≥0∞ := ENNReal.ofReal |dp (N w.1) w.2|

def density (N : E → E) (w : Phase) : ℝ≥0∞ :=
  if 0 < R.time w then cosine N w else 0

theorem duration_m : Measurable R.duration := R.measurable_time.ennreal_ofReal

theorem cosine_m {N : E → E} (hN : Measurable N) : Measurable (cosine N) :=
  (continuous_abs.measurable.comp (measurable_dp (hN.comp measurable_fst)
    measurable_snd)).ennreal_ofReal

theorem density_m {N : E → E} (hN : Measurable N) : Measurable (R.density N) :=
  Measurable.ite (measurableSet_lt measurable_const R.measurable_time)
    (cosine_m hN) measurable_const

theorem density_ne (N : E → E) (w : Phase) :
    R.density N w ≠ 0 ↔ 0 < R.time w ∧ dp (N w.1) w.2 ≠ 0 := by
  simp [density,cosine,ENNReal.ofReal_eq_zero]

theorem cancel_time (N : E → E) (w : Phase) :
    R.density N w * R.duration w = cosine N w * R.duration w := by
  unfold density duration
  split_ifs with h
  · rfl
  · rw [ENNReal.ofReal_of_nonpos (not_lt.mp h),mul_zero,mul_zero]

theorem ae_bulk : ∀ᵐ w ∂R.bulk, w.1 ∈ R.U ∧ dp w.2 w.2 = 1 := by
  unfold bulk
  exact (Measure.ae_prod_iff_ae_ae ((measurable_fst R.op.measurableSet).inter
    (measurableSet_eq_fun (measurable_dp measurable_snd measurable_snd) measurable_const))).mpr
      ((ae_restrict_mem R.op.measurableSet).mono fun _ hx =>
        omega_unit.mono fun _ hv => ⟨hx,hv⟩)

theorem flip_back : MeasurePreserving R.flip (R.bulk.map R.back) (R.bulk.map R.back) := by
  refine ⟨R.measurable_flip, ?_⟩
  rw [Measure.map_map R.measurable_flip R.measurable_back]
  calc
    _ = R.bulk.map (R.back ∘ reverse) := by
      apply Measure.map_congr
      filter_upwards [R.ae_bulk] with w hw
      exact (R.from_inside hw.1 (nonzero hw.2)).2.1
    _ = _ := by
      rw [← Measure.map_map R.measurable_back R.reverse_preserving.measurable,
        R.reverse_preserving.map_eq]

theorem duration_back :
    ∀ᵐ w ∂R.bulk.map R.back, R.duration (R.flip w) = R.duration w := by
  apply (ae_map_iff R.measurable_back.aemeasurable (measurableSet_eq_fun
    (R.duration_m.comp R.measurable_flip) R.duration_m)).mpr
  filter_upwards [R.ae_bulk] with w hw
  obtain ⟨p,v⟩ := w
  change p ∈ R.U ∧ dp v v = 1 at hw
  have hv := nonzero hw.2
  obtain ⟨ht,hf,_⟩ := R.from_inside hw.1 hv
  simp only [duration,comp_apply]
  rw [hf,(R.from_inside hw.1 (neg_ne_zero.mpr hv)).1,neg_neg,ht,add_comm]

end Room

namespace Atlas

variable {R : Room} {N : E → E} (A : Atlas R N)

def flux : Measure Phase := (A.sigma.prod omega).withDensity (R.density N)

theorem law :
    R.bulk.map R.back = A.flux.withDensity R.duration := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg R.measurable_back,flux,← withDensity_mul _
    (R.density_m A.regular) R.duration_m,lintegral_withDensity_eq_lintegral_mul _
    ((R.density_m A.regular).mul R.duration_m) hg,Room.bulk]
  have hm : Measurable (R.density N * R.duration * g) :=
    ((R.density_m A.regular).mul R.duration_m).mul hg
  rw [lintegral_prod_symm _ (show Measurable (fun x => g (R.back x)) from hg.comp R.measurable_back).aemeasurable,
    lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr_ae (omega_ne.mono fun v hv => ?_)
  dsimp only
  rw [A.formula hv hg]
  refine lintegral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [Pi.mul_apply]
  rw [R.cancel_time]
  exact mul_right_comm _ _ _

theorem flux_ae {p : Phase → Prop} :
    (∀ᵐ w ∂A.flux, p w) ↔ ∀ᵐ w ∂A.sigma.prod omega, R.density N w ≠ 0 → p w :=
  ae_withDensity_iff (R.density_m A.regular)

theorem positive : ∀ᵐ w ∂A.flux, 0 < R.time w :=
  A.flux_ae.mpr (Eventually.of_forall fun w hw => ((R.density_ne N w).mp hw).1)

theorem reciprocal :
    (R.bulk.map R.back).withDensity R.duration⁻¹ = A.flux := by
  rw [A.law,← withDensity_mul _ R.duration_m R.duration_m.inv]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_withDensity_eq_lintegral_mul _ (R.duration_m.mul R.duration_m.inv) hg]
  apply lintegral_congr_ae
  filter_upwards [A.positive] with w hw
  simp only [Pi.mul_apply,Pi.inv_apply,Room.duration,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top,one_mul]

theorem flip_preserving : MeasurePreserving R.flip A.flux A.flux := by
  have h := reweight R.flip_back R.duration_m.inv (R.duration_back.mono
    fun _ e => congrArg Inv.inv e)
  rw [A.reciprocal] at h
  exact h

theorem transfer {p : Phase → Prop} (hp : ∀ᵐ w ∂A.flux, p w) :
    ∀ᵐ w ∂R.bulk, p (R.back w) := by
  apply ae_of_ae_map R.measurable_back.aemeasurable
  rw [A.law]
  exact (ae_withDensity_iff R.duration_m).mpr (hp.mono fun _ h _ => h)

end Atlas
end Opt
