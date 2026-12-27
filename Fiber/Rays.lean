module

public import Fiber.Motion
public import Fiber.Ports

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

/-- Conditions for an individual physical flight, including the first-hit
test. At a port the reflected velocity is only used to continue the
auxiliary closed orbit. -/
def flightOK (w : Phase) : Prop :=
  let v := w.2
  let q := billiard.hit w
  dp v v = 1 ∧ Y v ≠ 0 ∧
  (∀ i, dp (angular i w.1) v ≠ 0 ∧ dp (angular i q) v ≠ 0) ∧
  0 < billiard.time w ∧
  (∀ t ∈ Ioo 0 (billiard.time w), line w.1 v t ∈ U) ∧
  q ∉ U ∧
  ((∃ i : Bool, q ∈ wall i ∧ dp (unitNormal i q) (unitNormal i q) = 1 ∧
      0 < dp (unitNormal i q) v ∧ step w = (q,v - (2*dp (unitNormal i q) v) • unitNormal i q)) ∨
    (q ∈ gate ∧ step w = (q,v)) ∨
    (q ∈ ends ∧ level true q < 0 ∧ 0 < level false q ∧ Y v < 0 ∧
      step w = (q,pt (X v) (-Y v) (Z v))))

def regularRay (w : Phase) : Prop := ∀ n : ℕ, flightOK (step^[n] w)
def firstExit (w : Phase) (n : ℕ) : Prop :=
  (step^[n+1] w).1 ∈ ends ∧ ∀ j : ℕ, j < n → (step^[j+1] w).1 ∉ ends

theorem flight_valid {w : Phase} (hv : dp w.2 w.2 = 1)
    (hy : Y w.2 ≠ 0) (ha : ∀ i, dp (angular i w.1) w.2 ≠ 0)
    (ht : 0 < billiard.time w) (hf : safe (billiard.flip w)) : flightOK w := by
  let q := billiard.hit w
  let v := w.2
  change safe (q,-v) at hf
  refine ⟨hv,hy,fun i => ⟨ha i,?_⟩,ht,fun _ h => billiard.before h.1 h.2,
    billiard.out_hit ht,?_⟩
  · have hh : dp (angular i q) (-v) ≠ 0 := hf.2.2.2.1 _
    exact fun h => hh (by rw [dp_neg]; exact neg_eq_zero.mpr h)
  by_cases he : Y q = 0
  · right
    obtain ⟨hu,hl⟩ := hf.1.2 he
    rcases hl.lt_or_gt with hg|hp
    · exact Or.inl ⟨⟨he,hg⟩,Prod.ext rfl (response_gate ⟨he,hg⟩ v)⟩
    · have hq : q ∈ ends := ⟨he,hu.le,hp.le⟩
      have hh : 0 < -Y v := (safe_port hf hq).2.2
      exact Or.inr ⟨hq,hu,hp,neg_pos.mp hh,Prod.ext rfl (response_port hq v)⟩
  · left
    let i := part (q,-v)
    have hq : q ∈ wall i := safe_side hf he
    have hh := (wall_density (v := -v) hq).mp (safe_density hf)
    rw [dp_neg,neg_lt_zero] at hh
    refine ⟨i,hq,unit_normal hq.2,?_,Prod.ext rfl (response_wall hq v)⟩
    change 0 < dp ((minor i)⁻¹ • normal i q) v
    rw [dp_comm,dp_smul,dp_comm]
    exact mul_pos (inv_pos.mpr (minor_pos _)) hh

theorem physical_ae : ∀ᵐ w ∂events, regularRay w := by
  filter_upwards [orbit_safe] with w hw n
  obtain ⟨h,h'⟩ := hw n
  exact flight_valid h.2.1 h.2.2.1 h.2.2.2.1 (safe_time h) h'

theorem exit_ports : ∀ᵐ w ∂events, regularRay w ∧
    ∃ n : ℕ, firstExit w n ∧
      ∀ i : Bool, w.1 ∈ aperture i → (step^[n+1] w).1 ∈ aperture (!i) := by
  filter_upwards [physical_ae,orbit_safe,exit_ae] with w hv ho he
  obtain ⟨n,hend,hfirst,hopp⟩ := he
  refine ⟨hv,n,⟨hend,hfirst⟩,fun i hi => ?_⟩
  obtain ⟨h0,h1⟩ := (aperture_iff _ _).mp hi
  have hh := hopp h0
  have hp0 := (safe_port (show safe w from (ho 0).1) h0).1
  have hpn := (safe_port (ho (n+1)).1 hend).1
  simp only [state,hp0,hpn,frame,sgn,axis,ite_true,sub_zero,one_mul] at hh
  apply (aperture_iff _ _).mpr
  refine ⟨hend,?_⟩
  rw [← h1]
  by_cases h : 0 < X w.1
  · rw [decide_eq_true h, decide_eq_false (fun h' => (hh.mp h') h)]
    rfl
  · rw [decide_eq_false h,decide_eq_true (hh.mpr h)]
    rfl

theorem event_escape : ∀ᵐ w ∂events, regularRay w ∧ ∃ n, firstExit w n :=
  exit_ports.mono fun _ h => ⟨h.1,h.2.imp fun _ he => he.1⟩

theorem resumed {p v : E} (hp : p ∈ U) (hv : v ≠ 0) :
    billiard.flip (p,v) = billiard.flip (billiard.back (p,v)) := by
  rw [(billiard.from_inside hp hv).2.1]
  change (billiard.hit (p,v),-v) = (billiard.hit (p,- -v),-v)
  rw [neg_neg]

theorem resumed_iterate {p v : E} (hp : p ∈ U) (hv : v ≠ 0) (n : ℕ) :
    step^[n+1] (p,v) = step^[n+1] (billiard.back (p,v)) := by
  rw [iterate_succ_apply,iterate_succ_apply]
  exact congrArg (step^[n]) (congrArg (scatter B) (resumed hp hv))

theorem interior_ae : ∀ᵐ w ∂billiard.bulk, regularRay w ∧ ∃ n, firstExit w n := by
  have hb : ∀ᵐ p ∂(volume : Measure E).restrict U, p ∈ V :=
    (ae_restrict_mem op_U.measurableSet).mono fun _ h => U_sub_V h
  have hy : ∀ᵐ w ∂billiard.bulk, Y w.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae direction_y
  filter_upwards [billiard.ae_bulk,hy,angular_ae _ hb,atlas.transfer event_escape,
    atlas.transfer (trace_preserves.quasiMeasurePreserving.ae safe_ae)] with w hw hyv ha he hf
  obtain ⟨p,v⟩ := w
  have hp : p ∈ U := hw.1
  have hv : dp v v = 1 := hw.2
  have h := resumed_iterate hp (nonzero hv)
  obtain ⟨hr,n,hn,hfirst⟩ := he
  refine ⟨?_,n,?_,?_⟩
  · intro j
    cases j with
    | zero =>
      apply flight_valid hv hyv ha (billiard.interior_pos hp (nonzero hv))
      rw [resumed hp (nonzero hv)]
      exact hf
    | succ k =>
      rw [h k]
      exact hr _
  · rw [h n]
    exact hn
  · intro j hj
    rw [h j]
    exact hfirst j hj

end Opt
