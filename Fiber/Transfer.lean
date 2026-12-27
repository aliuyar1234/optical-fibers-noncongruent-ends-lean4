module

public import Fiber.Rays

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def sky : Measure S := (volume : Measure J).toSphere

instance finite_sky : IsFiniteMeasure sky := by unfold sky; infer_instance

def inbound : Set S := {v | 0 < Y (sphereCoord v)}

def enterMeasure (i : Bool) : Measure (D × S) :=
  ((volume : Measure D).restrict (port i)).prod (sky.restrict inbound)

def launch (z : D × S) : Phase := (plate z.1, sphereCoord z.2)
def interiorLaunch (z : E × S) : Phase := (z.1, sphereCoord z.2)

theorem inbound_m : MeasurableSet inbound :=
  measurableSet_lt measurable_const sphereCoord_measurable.fst.snd

theorem sphere_law : MeasurePreserving sphereCoord sky omega := ⟨sphereCoord_measurable,rfl⟩

theorem flat_law : MeasurePreserving plate ((volume : Measure D).restrict footprints)
    flatFace.surface := ⟨continuous_plate.measurable,rfl⟩

theorem launch_law : MeasurePreserving launch
    (((volume : Measure D).restrict footprints).prod sky)
    (flatFace.surface.prod omega) := flat_law.prod sphere_law

theorem inbound_ae {i : Bool} : ∀ᵐ z ∂enterMeasure i, z.1 ∈ port i ∧ z.2 ∈ inbound :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (port_meas i))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem inbound_m))

theorem launch_valid {i : Bool} {P : Phase → Prop} (hp : ∀ᵐ w ∂events, P w) :
    ∀ᵐ z ∂enterMeasure i, P (launch z) := by
  have hh : flatFace.surface ≤ atlas.sigma := Measure.le_sum (fun j => (atlas.chart j).surface) 0
  have h0 := atlas.flux_ae.mp hp
  have h1 : ∀ᵐ w ∂flatFace.surface.prod omega, w.1 ∈ clean ∧
      (billiard.density N w ≠ 0 → P w) :=
    (Measure.quasiMeasurePreserving_fst.ae flat_clean).and
      (h0.filter_mono (ae_mono (Measure.prod_mono hh le_rfl)))
  have hsub : port i ⊆ footprints := fun _ h => (plate_ends h).1.2.1
  have hm : enterMeasure i ≤ ((volume : Measure D).restrict footprints).prod sky :=
    Measure.prod_mono (Measure.restrict_mono_set _ hsub) Measure.restrict_le_self
  filter_upwards [inbound_ae, (launch_law.quasiMeasurePreserving.ae h1).filter_mono
    (ae_mono hm)] with z hz h
  have hv : 0 < Y (sphereCoord z.2) := hz.2
  exact h.2 ((plane_density h.1 rfl).mpr ⟨hv.ne',Or.inl hv⟩)

theorem transmission (i : Bool) : ∀ᵐ z ∂enterMeasure i,
    regularRay (launch z) ∧ ∃ n : ℕ, firstExit (launch z) n ∧
      (step^[n+1] (launch z)).1 ∈ aperture (!i) := by
  filter_upwards [inbound_ae,launch_valid (i := i) exit_ports] with z hz h
  obtain ⟨hr,n,he,ht⟩ := h
  exact ⟨hr,n,he,ht i ⟨z.1,hz.1,rfl⟩⟩

theorem wall_volume_null (i : Bool) : ∀ᵐ p : E, level i p ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure D)) (ν := (volume : Measure ℝ))
    (measurableSet_eq_fun (level_cont i).measurable measurable_const).compl).mpr
  refine Eventually.of_forall fun x => ?_
  let y := √(minor i ^ 2 - (rad i (x,0) - major i)^2)
  have ne (a : ℝ) : ∀ᵐ z : ℝ, z ≠ a := by rw [ae_iff]; simp
  filter_upwards [ne y,ne (-y)] with z h1 h2
  intro h
  have he : z ^ 2 = minor i ^ 2 - (rad i (x,0) - major i)^2 := by
    change (rad i (x,0) - major i)^2 + z^2 - minor i^2 = 0 at h
    linarith
  have hy : y = |z| := by unfold y; rw [← he,Real.sqrt_sq_eq_abs]
  rcases le_total 0 z with h|h
  · exact h1 (by rw [hy,abs_of_nonneg h])
  · exact h2 (by rw [hy,abs_of_nonpos h,neg_neg])

theorem plane_volume_null : ∀ᵐ p : E, Y p ≠ 0 := by
  have h : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff]; simp
  have h' : ∀ᵐ z : D, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h
  exact Measure.quasiMeasurePreserving_fst.ae h'

theorem volume_ae : V =ᵐ[(volume : Measure E)] U := by
  filter_upwards [wall_volume_null true,wall_volume_null false,plane_volume_null] with p ha hb hy
  refine ⟨fun h => ?_,fun h => U_sub_V h⟩
  rcases V_decomp h with h|h|h|h
  · exact h
  · exact (hy h.1).elim
  · exact (ha h.2).elim
  · exact (hb h.2).elim

theorem volume_law :
    MeasurePreserving interiorLaunch (((volume : Measure E).restrict V).prod sky)
      billiard.bulk := by
  rw [Measure.restrict_congr_set volume_ae]
  exact (MeasurePreserving.id _).prod sphere_law

theorem escape : ∀ᵐ z ∂((volume : Measure E).restrict V).prod sky,
    z.1 ∈ interior V ∧ regularRay (interiorLaunch z) ∧
      ∃ n : ℕ, firstExit (interiorLaunch z) n := by
  filter_upwards [volume_law.quasiMeasurePreserving.ae billiard.ae_bulk,
    volume_law.quasiMeasurePreserving.ae interior_ae] with z h he
  exact ⟨interior_maximal U_sub_V op_U h.1,he⟩

end Opt
