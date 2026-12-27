module

public import Fiber.EndSmooth
public import Fiber.Product
public import Fiber.OpenPort

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal

namespace Opt

theorem boundary_label : frontier V =
    (aperture true ∪ aperture false) ∪ (sheet true ∪ sheet false) := by
  rw [boundary_V,partition_ends]

theorem no_isometry :
    ¬ ∃ f : J → J, Isometry f ∧
      f '' (coord ⁻¹' aperture false) = coord ⁻¹' aperture true := by
  rintro ⟨f,hi,he⟩
  let g := fun p : E => coord (f (coord.symm p))
  apply noncongruent
  refine ⟨g,?_,?_⟩
  · ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      change f (coord.symm p) ∈ coord ⁻¹' aperture true
      rw [← he]
      exact ⟨coord.symm p,by rw [mem_preimage,LinearEquiv.apply_symm_apply]; exact hp,rfl⟩
    · intro hq
      have hh : coord.symm q ∈ coord ⁻¹' aperture true := by
        rw [mem_preimage,LinearEquiv.apply_symm_apply]
        exact hq
      rw [← he] at hh
      obtain ⟨x,hx,hfx⟩ := hh
      exact ⟨coord x,hx,by simp [g,hfx]⟩
  · intro p _ q _
    have hd := hi.dist_eq (coord.symm p) (coord.symm q)
    rw [dist_eq_norm,dist_eq_norm] at hd
    unfold g
    rw [← map_sub,dp_coord,hd,← map_sub,← dp_coord,LinearEquiv.apply_symm_apply]

theorem positive_events : 0 < events univ := by
  by_contra! h
  have he : ∀ᵐ _w ∂events, False := by
    rw [ae_iff]
    simpa using (nonpos_iff_eq_zero.mp h)
  have he' := launch_valid (i := true) he
  rw [ae_iff] at he'
  exact (positive_enter true).ne' (by simpa using he')

def surfaceMeasure : Measure E := Measure.sum
    ![((volume : Measure D).restrict footprints).map plate,
      ((volume : Measure D).restrict angles).map (torus true),
      ((volume : Measure D).restrict angles).map (torus false)]

def explicitFlux : Measure Phase := (surfaceMeasure.prod omega).withDensity (billiard.density N)

theorem explicit_law : explicitFlux = events := by
  have h : surfaceMeasure = atlas.sigma := by
    unfold surfaceMeasure Atlas.sigma
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold explicitFlux
  rw [h]
  rfl

theorem measure_certificate :
    IsFiniteMeasure explicitFlux ∧ 0 < explicitFlux univ ∧
    MeasurePreserving step explicitFlux explicitFlux ∧
    MeasurePreserving billiard.flip explicitFlux explicitFlux ∧
    billiard.bulk.map billiard.back = explicitFlux.withDensity billiard.duration ∧
    (∀ᵐ w ∂explicitFlux, w.1 ∈ clean ∧ dp (N w.1) w.2 ≠ 0 ∧ regularRay w ∧
      ∃ n : ℕ, firstExit w n ∧
        ∀ i : Bool, w.1 ∈ aperture i → (step^[n+1] w).1 ∈ aperture (!i)) := by
  rw [explicit_law]
  refine ⟨events_finite,positive_events,step_law,trace_preserves,atlas.law,?_⟩
  filter_upwards [safe_ae,exit_ports] with w h e
  exact ⟨h.1,h.2.2.2.2.2,e⟩

theorem inlet_certificate (i : Bool) : 0 < enterMeasure i univ ∧
    ∀ᵐ z ∂enterMeasure i, let w := launch z
      level true w.1 < 0 ∧ 0 < level false w.1 ∧ 0 < Y w.2 ∧ regularRay w ∧
        ∃ n : ℕ, firstExit w n ∧ (step^[n+1] w).1 ∈ aperture (!i) := by
  refine ⟨positive_enter i,?_⟩
  filter_upwards [inbound_ae,launch_valid (i := i) safe_ae,transmission i] with z h r t
  obtain ⟨ha,hb⟩ := r.1.2 rfl
  have he := (plate_ends h.1).1
  exact ⟨ha,lt_of_le_of_ne he.2.2 hb.symm,h.2,t⟩

theorem wall_certificate (i : Bool) :
    IsPathConnected (sheet i) ∧ IsClosed (sheet i) ∧
    ContDiff ℝ ⊤ (poly i) ∧
    (∀ p : E, (poly i p = 0 ↔ level i p = 0) ∧ (poly i p < 0 ↔ level i p < 0)) ∧
    ∀ p ∈ sheet i, wallChart p ∧
      dp (unitNormal i p) (unitNormal i p) = 1 ∧
      (Y p = 0 → Y (unitNormal i p) = 0) ∧
      0 < 8 * major i * rad i p * minor i ∧
      ∀ v, fderiv ℝ (poly i) p v =
        (8 * major i * rad i p * minor i) * dp (unitNormal i p) v := by
  refine ⟨sheet_connected i,sheet_closed i,poly_smooth i,
    fun p => ⟨(poly_sign i p).2.1,(poly_sign i p).1⟩,?_⟩
  intro p h
  have hd := minor_pos i
  refine ⟨wall_chart_at h,unit_normal h.2,?_,
    mul_pos (mul_pos (mul_pos (by norm_num) (major_pos _)) (rad_pos h.2.le)) hd,?_⟩
  · intro hy
    change (minor i)⁻¹ * Y (normal i p) = 0
    rw [normal_plane hy,mul_zero]
  · intro v
    rw [poly_grad h.2,unitNormal,dp_comm ((minor i)⁻¹ • normal i p) v,dp_smul,dp_comm v]
    field_simp

theorem port_certificate (i : Bool) : IsCompact (port i) ∧ IsPathConnected (port i) ∧
    IsPathConnected (interior (port i)) ∧ closure (interior (port i)) = port i ∧
    (volume : Measure D) (port i) = ENNReal.ofReal (15 * π) ∧
    ∀ p ∈ frontier (port i), endChart (port i) p :=
  ⟨port_compact i,port_connected i,port_open_connected i,port_regular i,port_area i,port_chart i⟩

end Opt
