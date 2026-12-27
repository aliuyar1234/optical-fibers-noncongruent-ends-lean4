module

public import Fiber.Assembly

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal

namespace Opt

def clean : Set E := {p | p ∈ frontier billiard.U ∧
  (Y p = 0 → level true p < 0 ∧ level false p ≠ 0)}

def angular (i : Bool) (p : E) := pt (-Y p) (X p - axis i) 0

def safe (w : Phase) : Prop :=
  w.1 ∈ clean ∧ dp w.2 w.2 = 1 ∧ Y w.2 ≠ 0 ∧
  (∀ i, dp (angular i w.1) w.2 ≠ 0) ∧
  0 < billiard.time w ∧ dp (N w.1) w.2 ≠ 0

theorem rim_null (i : Bool) : ∀ᵐ a : D, level i (plate a) ≠ 0 := by
  have hm := (measurableSet_eq_fun
    ((level_cont i).comp continuous_plate).measurable (measurable_const (a := (0:ℝ)))).compl
  apply (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) hm).mpr
  refine Eventually.of_forall fun x => ?_
  let y := √(minor i ^ 2 - (rad i (plate (x,0)) - major i)^2)
  have ne (a : ℝ) : ∀ᵐ z : ℝ, z ≠ a := by rw [ae_iff]; simp
  filter_upwards [ne y,ne (-y)]
    with z h1 h2
  intro h
  have he : z ^ 2 = minor i ^ 2 - (rad i (plate (x,0)) - major i)^2 := by
    change (rad i (plate (x,0)) - major i)^2 + z^2 - minor i^2 = 0 at h
    linarith
  have hy : y = |z| := by unfold y; rw [← he,Real.sqrt_sq_eq_abs]
  rcases le_total 0 z with h|h
  · exact h1 (by rw [hy,abs_of_nonneg h])
  · exact h2 (by rw [hy,abs_of_nonpos h,neg_neg])

theorem clean_meas : MeasurableSet clean := by
  have hm : MeasurableSet {p | Y p = 0} :=
    measurableSet_eq_fun measurable_fst.snd measurable_const
  have he : clean = frontier billiard.U ∩
      ({p | Y p = 0}ᶜ ∪ ({p | level true p < 0} ∩ {p | level false p = 0}ᶜ)) := by
    ext p
    simp only [clean,mem_inter_iff,mem_union,mem_compl_iff,mem_ofPred,imp_iff_not_or,ne_eq]
  rw [he]
  exact isClosed_frontier.measurableSet.inter
    (hm.compl.union ((isOpen_lt (level_cont true) continuous_const).measurableSet.inter
      (measurableSet_eq_fun (level_cont false).measurable measurable_const).compl))

theorem flat_clean : ∀ᵐ p ∂flatFace.surface, p ∈ clean := by
  apply (ae_map_iff continuous_plate.measurable.aemeasurable clean_meas).mpr
  filter_upwards [ae_restrict_mem footprints_meas,
      ae_restrict_of_ae (rim_null true),ae_restrict_of_ae (rim_null false)] with a ha hu hl
  exact ⟨flatFace.cover ha,fun _ => ⟨lt_of_le_of_ne ha hu,hl⟩⟩

theorem round_clean (i : Bool) : ∀ᵐ p ∂(roundFace i).surface, p ∈ clean := by
  apply (ae_map_iff (torus_smooth i).continuous.measurable.aemeasurable clean_meas).mpr
  filter_upwards [ae_restrict_mem (roundFace i).bm] with a ha
  refine ⟨(roundFace i).cover ha,fun h => ?_⟩
  have hh := (torus_wall i ha).1
  rw [h,mul_zero] at hh
  exact hh.false.elim

theorem sigma_clean : ∀ᵐ p ∂atlas.sigma, p ∈ clean := by
  apply Measure.ae_sum_iff.mpr
  intro i
  fin_cases i
  · exact flat_clean
  · exact round_clean true
  · exact round_clean false

theorem angular_nonzero {p : E} (h : p ∈ V) (i : Bool) : angular i p ≠ 0 := by
  intro he
  have hx : X p = axis i := sub_eq_zero.mp (congrArg Y he)
  have hy : Y p = 0 := neg_eq_zero.mp (congrArg X he)
  have h0 := (rad_bounds ((on_plane hy).2.mp h)).1
  have hr := rad_sq true p
  rw [hx,hy] at hr
  cases i <;> simp only [axis,Bool.false_eq_true,ite_true,ite_false] at hr <;> nlinarith

theorem sigma_V : ∀ᵐ p ∂atlas.sigma, p ∈ V := by
  filter_upwards [sigma_clean] with p hp
  exact closure_U ▸ (show p ∈ closure U from hp.1.1)

theorem angular_meas (i : Bool) : Measurable (angular i) := by
  unfold angular pt X Y
  fun_prop

theorem angular_ae (σ : Measure E) (hv : ∀ᵐ p ∂σ, p ∈ V) :
    ∀ᵐ w ∂σ.prod omega, ∀ i, dp (angular i w.1) w.2 ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_dp
    ((angular_meas i).comp measurable_fst) measurable_snd) measurable_const).compl).mpr
  exact hv.mono fun _ h => omega_orthogonal (angular_nonzero h i)

theorem direction_y : ∀ᵐ v ∂omega, Y v ≠ 0 := by
  have h : ey ≠ 0 := by
    intro he
    have e : (1:ℝ) = 0 := congrArg Y he
    norm_num at e
  simpa only [dp_ey] using omega_orthogonal h

theorem safe_ae : ∀ᵐ w ∂events, safe w := by
  apply atlas.flux_ae.mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae sigma_clean,
    Measure.quasiMeasurePreserving_snd.ae omega_unit,
    Measure.quasiMeasurePreserving_snd.ae direction_y,angular_ae _ sigma_V] with w h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,(billiard.density_ne N w).mp h5⟩

theorem square_bound {i : Bool} {p : E} (h : p ∈ wall i) :
    dp (N p) (N p) ≤ 3136 := by
  rw [(values_wall h).1,areaVec,dp_smul,dp_comm,dp_smul,normal_sq h.2,← mul_assoc,← sq]
  have hr := rad_bounds h.2.le
  have hm : minor i ^ 2 ≤ 16 := by cases i <;> norm_num [minor]
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans (by nlinarith)

theorem N_bound {p : E} (h : p ∈ clean) : dp (N p) (N p) ≤ 3136 := by
  have hf := h.1
  rw [boundary_room] at hf
  rcases hf with he|hr|hr
  · rw [(values_plane he.1).1,dp_ey]
    norm_num [Y,ey,pt]
  · exact square_bound hr
  · exact square_bound hr

theorem cosine_bound {n v : E} (hn : dp n n ≤ 3136) (hv : dp v v = 1) :
    |dp n v| ≤ 2000 := by
  unfold dp at *
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (X n+X v),sq_nonneg (Y n+Y v),sq_nonneg (Z n+Z v)]
  · nlinarith [sq_nonneg (X n-X v),sq_nonneg (Y n-Y v),sq_nonneg (Z n-Z v)]

instance events_finite : IsFiniteMeasure events := by
  apply isFiniteMeasure_withDensity
  have h : ∀ᵐ w ∂atlas.sigma.prod omega, billiard.density N w ≤ ENNReal.ofReal 2000 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae sigma_clean,
      Measure.quasiMeasurePreserving_snd.ae omega_unit] with w hw hv
    unfold Room.density
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (cosine_bound (N_bound hw) hv)
    · exact bot_le
  apply ne_top_of_le_ne_top _ (lintegral_mono_ae h)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end Opt
