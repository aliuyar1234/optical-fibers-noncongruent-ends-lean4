module

public import Fiber.Frames

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def response (p v : E) := spin (B p) (-v)
def arrival (p v : E) := frame (part (p,-v)) p v

theorem step_eq (w : Phase) :
    step w = (billiard.hit w,response (billiard.hit w) w.2) := rfl

theorem response_port {p : E} (h : p ∈ ends) (v : E) :
    response p v = pt (X v) (-Y v) (Z v) := by
  unfold response
  rw [(values_plane h.1).2,ite_eq_right h.2.2.not_gt,spin,neg_neg,dp_neg,dp_ey,dp_ey]
  ext <;> simp [ey,pt,X,Y,Z]
  ring

theorem response_gate {p : E} (h : p ∈ gate) (v : E) : response p v = v := by
  unfold response
  rw [(values_plane h.1).2,ite_eq_left h.2,spin_zero,neg_neg]

def unitNormal (i : Bool) (p : E) : E := (minor i)⁻¹ • normal i p

theorem unit_normal {i : Bool} {p : E} (h : level i p = 0) :
    dp (unitNormal i p) (unitNormal i p) = 1 := by
  have hd := minor_pos i
  rw [unitNormal,dp_smul,dp_comm,dp_smul,normal_sq h]
  field_simp

theorem response_wall {i : Bool} {p : E} (h : p ∈ wall i) (v : E) :
    response p v = v - (2 * dp (unitNormal i p) v) • unitNormal i p := by
  have hd := minor_pos i
  unfold response
  rw [(values_wall h).2,spin,neg_neg,dp_neg,normal_sq h.2,unitNormal,dp_comm
    ((minor i)⁻¹ • normal i p) v,dp_smul,dp_comm v,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  field_simp

theorem port_turn {p v : E} (hp : safe (p,-v)) (he : p ∈ ends) :
    Fiber.Port (arrival p v) (state (p,response p v)) := by
  obtain ⟨hl,hy,hv⟩ := safe_port hp he
  change Y p = 0 at hy
  change 0 < -Y v at hv
  have hl' : part (p,response p v) = true := by
    rw [response_port he]
    simp only [part,hy,ite_true]
    exact decide_eq_true hv
  unfold arrival state
  rw [hl,hl',response_port he]
  change 1 * Y p = 0 ∧ 1 * Y v < 0 ∧ 1 * Y p = 0 ∧ _ ∧ 1 * (-Y v) = -(1 * Y v)
  exact ⟨by rw [one_mul,hy],by rw [one_mul]; exact neg_pos.mp hv,by rw [one_mul,hy],rfl,by rw [one_mul,one_mul]⟩

theorem wall_turn {p v : E} (hp : safe (p,-v)) (hy : Y p ≠ 0) :
    Fiber.Side (arrival p v) (state (p,response p v)) := by
  have h := safe_side hp hy
  have hl : part (p,response p v) = part (p,-v) := by simp [part,hy]
  unfold state arrival
  rw [hl]
  let i := part (p,-v)
  let c := 2 * dp (normal i p) (-v) / dp (normal i p) (normal i p)
  have he : response p v = v + c • normal i p := by
    unfold response
    rw [(values_wall h).2,spin,neg_neg]
  refine ⟨rfl,rfl,rfl,c*(rad i p-major i)/rad i p,?_,?_⟩
  · rw [he]
    change sgn i * (X v + c*((rad i p-major i)*(X p-axis i)/rad i p)) =
      sgn i * X v + c*(rad i p-major i)/rad i p * (sgn i*(X p-axis i))
    ring
  · rw [he]
    change sgn i * (Y v + c*((rad i p-major i)*Y p/rad i p)) =
      sgn i * Y v + c*(rad i p-major i)/rad i p * (sgn i*Y p)
    ring

theorem gate_turn {p v : E} (hp : safe (p,-v)) (hg : p ∈ gate) :
    Fiber.Seam (arrival p v) (state (p,response p v)) := by
  have hy := hg.1
  have hv : -Y v ≠ 0 := hp.2.2.1
  have hx : (X p)^2 ≥ 36 := by
    have hl := nesting hg.2.le
    have hr := (rad_bounds hl.le).1
    have ht := rad_sq true p
    rw [hy] at ht
    norm_num [axis] at ht
    nlinarith
  rw [response_gate hg]
  unfold arrival state
  have hpv : Y (-v) = -Y v := rfl
  rcases hv.lt_or_gt with hl|hu
  · have hlt : 0 < Y v := neg_neg_iff_pos.mp hl
    have he : part (p,-v) = false := by simp [part,hy,hpv,hl.not_gt]
    have he' : part (p,v) = true := by simp [part,hy,hlt]
    rw [he,he']
    change (-1:ℝ)*Y p = 0 ∧ -1*Y v < 0 ∧ 1*Y p = 0 ∧
      1*(X p-0) = 1 - -1*(X p-1) ∧ 1*Y v = -(-1*Y v) ∧
      (-1*(X p-1) < 0 ∨ 1 < -1*(X p-1))
    refine ⟨by rw [hy,mul_zero],by linarith,by rw [hy,mul_zero],by ring,by ring,?_⟩
    by_contra! h
    nlinarith
  · have hlt : Y v < 0 := neg_pos.mp hu
    have he : part (p,-v) = true := by simp [part,hy,hpv,hu]
    have he' : part (p,v) = false := by simp [part,hy,hlt.not_gt]
    rw [he,he']
    change 1*Y p = 0 ∧ 1*Y v < 0 ∧ -1*Y p = 0 ∧
      -1*(X p-1) = 1 - 1*(X p-0) ∧ -1*Y v = -(1*Y v) ∧
      (1*(X p-0) < 0 ∨ 1 < 1*(X p-0))
    refine ⟨by rw [hy,mul_zero],by linarith,by rw [hy,mul_zero],by ring,by ring,?_⟩
    by_contra! h
    nlinarith

theorem response_cases {p v : E} (hp : safe (p,-v)) :
    (portEvent (p,response p v) ∧ Fiber.Port (arrival p v) (state (p,response p v))) ∨
    (¬portEvent (p,response p v) ∧
    (Fiber.Side (arrival p v) (state (p,response p v)) ∨
      Fiber.Seam (arrival p v) (state (p,response p v)))) := by
  by_cases he : p ∈ ends
  · exact Or.inl ⟨he,port_turn hp he⟩
  refine Or.inr ⟨he,?_⟩
  by_cases hy : Y p = 0
  · have ha := hp.1.2 hy
    exact Or.inr (gate_turn hp ⟨hy,lt_of_not_ge (fun hh => he ⟨hy,ha.1.le,hh⟩)⟩)
  · exact Or.inl (wall_turn hp hy)

theorem arrival_good {p v : E} (hp : safe (p,-v)) : Fiber.Good (arrival p v) := by
  apply good_frame (part_line (safe_time hp)).1
  intro h
  have hh : dp (angular (part (p,-v)) p) (-v) ≠ 0 := hp.2.2.2.1 _
  exact hh (by rw [dp_neg,h,neg_zero])

theorem motion {w : Phase} (hw : safe w) (hf : safe (billiard.flip w)) (hs : safe (step w)) :
    Fiber.Event state portEvent step w := by
  obtain ⟨p,v⟩ := w
  refine ⟨safe_good hw,safe_good hs,?_,arrival (billiard.hit (p,v)) v,
    arrival_good hf,?_,response_cases hf⟩
  · intro he
    obtain ⟨ht,hy,hv⟩ := safe_port hw he
    unfold state
    rw [ht]
    exact ⟨by change 1 * Y (p,v).1 = 0; rw [hy,one_mul],upper_sign hv⟩
  · have he := (part_line (safe_time hw)).2.2.1
    unfold arrival
    change Fiber.Chord _ (frame (part (billiard.flip (p,v))) _ _)
    rw [he]
    exact frame_chord _ _ _ (safe_time hw)

theorem exit_ae : ∀ᵐ w ∂events, ∃ n : ℕ, portEvent (step^[n+1] w) ∧
    (∀ j : ℕ, j < n → ¬portEvent (step^[j+1] w)) ∧
    (portEvent w → (0 < (state (step^[n+1] w)).x ↔ ¬ 0 < (state w).x)) := by
  apply Fiber.transmission step_law state portEvent height_meas
  filter_upwards [safe_ae,trace_preserves.quasiMeasurePreserving.ae safe_ae,
    step_law.quasiMeasurePreserving.ae safe_ae] with w hw hf hs
  exact motion hw hf hs

end Opt
