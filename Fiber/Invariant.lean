module

public import Fiber.Regular

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal

namespace Opt

theorem no_out {p v : E} (h : 0 < billiard.time (p,v))
    (h' : ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∉ V) : False := by
  obtain ⟨_,hin,hout⟩ := ((billiard.after_start h).and h').exists
  exact hout (U_sub_V hin)

theorem wall_cos {i : Bool} {p v : E} (h : p ∈ wall i) :
    dp (N p) v = rad i p * dp (normal i p) v := by
  rw [(values_wall h).1,areaVec,dp_comm,dp_smul,dp_comm]

theorem wall_density {i : Bool} {p v : E} (h : p ∈ wall i) :
    billiard.density N (p,v) ≠ 0 ↔ dp (normal i p) v < 0 := by
  rw [billiard.density_ne]
  change 0 < billiard.time (p,v) ∧ dp (N p) v ≠ 0 ↔ _
  rw [wall_cos h]
  constructor
  · rintro ⟨ht,hd⟩
    exact lt_of_le_of_ne (le_of_not_gt fun h' => no_out ht (wall_outside h h'))
      (right_ne_zero_of_mul hd)
  · intro hn
    have hv : v ≠ 0 := by
      rintro rfl
      simp [dp,X,Y,Z] at hn
    exact ⟨billiard.time_pos hv (wall_inside h hn),mul_ne_zero (rad_pos h.2.le).ne' hn.ne⟩

theorem upper_sign {v : E} (h : 0 < Y v) : 0 < sgn true * Y v := by
  simpa [sgn] using h

theorem lower_sign {v : E} (h : Y v < 0) : 0 < sgn false * Y v := by
  simpa [sgn] using h

theorem plane_density {p v : E} (hc : p ∈ clean) (hy : Y p = 0) :
    billiard.density N (p,v) ≠ 0 ↔ Y v ≠ 0 ∧ (0 < Y v ∨ level false p < 0) := by
  obtain ⟨ha,hb⟩ := hc.2 hy
  rw [billiard.density_ne]
  change 0 < billiard.time (p,v) ∧ dp (N p) v ≠ 0 ↔ _
  rw [(values_plane hy).1,dp_ey]
  constructor
  · rintro ⟨ht,hv⟩
    refine ⟨hv,?_⟩
    rcases lt_or_gt_of_ne hv with h|h
    · exact Or.inr (lt_of_le_of_ne (le_of_not_gt fun h' =>
        no_out ht (plane_outside hy h' (lower_sign h))) hb)
    · exact Or.inl h
  · rintro ⟨hv,h⟩
    refine ⟨billiard.time_pos (fun he => hv (congrArg Y he)) ?_,hv⟩
    rcases lt_or_gt_of_ne hv with hl|hu
    · exact plane_inside hy (h.resolve_left hl.not_gt) (lower_sign hl)
    · exact plane_inside hy ha (upper_sign hu)

theorem density_congr {p v v' : E}
    (h : billiard.density N (p,v') ≠ 0 ↔ billiard.density N (p,v) ≠ 0)
    (hc : |dp (N p) v'| = |dp (N p) v|) :
    billiard.density N (p,v') = billiard.density N (p,v) := by
  by_cases hv : billiard.density N (p,v) = 0
  · exact (not_ne_iff.mp (fun h' => h.mp h' hv)).trans hv.symm
  have ht := ((billiard.density_ne N _).mp hv).1
  have ht' := ((billiard.density_ne N _).mp (h.mpr hv)).1
  simp only [Room.density,ite_eq_left ht,ite_eq_left ht',Room.cosine,hc]

theorem scatter_wall {i : Bool} {p v : E} (h : p ∈ wall i) :
    billiard.density N (scatter B (p,v)) = billiard.density N (p,v) := by
  change billiard.density N (p,spin (B p) v) = _
  rw [(values_wall h).2]
  apply density_congr
  · rw [wall_density h,wall_density h,dp_spin]
  · rw [wall_cos h,wall_cos h,dp_spin]

theorem scatter_plane {p v : E} (hc : p ∈ clean) (hy : Y p = 0) :
    billiard.density N (scatter B (p,v)) = billiard.density N (p,v) := by
  change billiard.density N (p,spin (B p) v) = _
  rw [(values_plane hy).2]
  by_cases hg : level false p < 0
  · rw [ite_eq_left hg,spin_zero]
    apply density_congr
    · rw [plane_density hc hy,plane_density hc hy]
      simp [Y,hg]
    · rw [dp_neg,abs_neg]
  · rw [ite_eq_right hg]
    have he : Y (spin ey v) = Y v := by simpa only [dp_ey] using dp_spin ey v
    apply density_congr
    · rw [plane_density hc hy,plane_density hc hy,he]
    · rw [(values_plane hy).1,dp_spin]

theorem scatter_law : MeasurePreserving (scatter B) events events := by
  apply reweight (scatter_preserving atlas.sigma B_meas) (billiard.density_m N_meas)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae sigma_clean] with w hw
  have hf := hw.1
  rw [boundary_room] at hf
  rcases hf with he|hr|hr
  · exact scatter_plane hw he.1
  · exact scatter_wall hr
  · exact scatter_wall hr

theorem step_law : MeasurePreserving step events events :=
  scatter_law.comp trace_preserves

theorem orbit_safe : ∀ᵐ w ∂events, ∀ n : ℕ,
    safe (step^[n] w) ∧ safe (billiard.flip (step^[n] w)) := by
  apply ae_all_iff.mpr
  intro n
  exact (step_law.quasiMeasurePreserving.iterate n).ae
    (safe_ae.and (trace_preserves.quasiMeasurePreserving.ae safe_ae))

end Opt
