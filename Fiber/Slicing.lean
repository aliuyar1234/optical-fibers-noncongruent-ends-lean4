module

public import Fiber.Ports
public import Fiber.Boundary

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

theorem inward_derivative {g : ℝ → ℝ} {a : ℝ}
    (h0 : g 0 = 0) (hd : HasDerivWithinAt g a (Ioi 0) 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ g t) : 0 ≤ a := by
  by_contra! hneg
  obtain ⟨t,ht,ht',ht0⟩ :=
    ((hd.limsup_slope_le' (lt_irrefl _) hneg).and (h.and self_mem_nhdsWithin)).exists
  rw [slope_def_field,h0,sub_zero,sub_zero] at ht
  exact ht.not_ge (div_nonneg ht' (le_of_lt ht0))

/-- The restriction of any regular collar to a radial unit segment
starting at the inner boundary would have a nonzero transverse speed.
The reentrant rim forces that speed to vanish. -/
theorem rim_obstruction (F : ℝ → ℝ → E) (d : ℝ → ℝ)
    (h0 : ∀ x ∈ Icc (11:ℝ) 12, F x 0 = pt x 0 0)
    (hc : ∀ x ∈ Icc (11:ℝ) 12, ContinuousWithinAt (F x) (Ioi 0) 0)
    (hv : ∀ x ∈ Icc (11:ℝ) 12, ∀ᶠ t in 𝓝[>] (0:ℝ), F x t ∈ V)
    (hd : ∀ x ∈ Icc (11:ℝ) 12,
      HasDerivWithinAt (fun t => Y (F x t)) (d x) (Ioi 0) 0)
    (hcont : ContinuousWithinAt d (Ioi 11) 11)
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), F 11 t ∈ sheet true ∪ sheet false) :
    d 11 = 0 := by
  have hp : ∀ x ∈ Ioc (11:ℝ) 12, 0 ≤ d x := by
    intro x hx
    have hu : x ∈ Icc (11:ℝ) 12 := ⟨hx.1.le,hx.2⟩
    have hpos : 0 < level false (F x 0) := by
      rw [h0 x hu,(right_levels (p := pt x 0 0) rfl
        (show 1 ≤ x by linarith [hx.1])).2]
      change 0 < (x-10)^2 + (0:ℝ)^2 - 1
      nlinarith [hx.1]
    apply inward_derivative (g := fun t => Y (F x t)) (by rw [h0 x hu]) (hd x hu)
    filter_upwards [hv x hu,(hc x hu).tendsto.eventually
      ((isOpen_lt continuous_const (level_cont false)).eventually_mem hpos)] with t ht ht'
    rcases ht with hl|hr
    · simpa only [sgn,ite_true,one_mul] using hl.1
    · exact (not_le_of_gt ht' hr.2).elim
  have hnn : 0 ≤ d 11 := by
    have h' : ∀ᶠ x in 𝓝[>] (11:ℝ), d x ∈ Ici 0 := by
      exact (nhdsGT_basis _).eventually_iff.mpr ⟨12,by norm_num,fun x hx =>
        hp x ⟨hx.1,hx.2.le⟩⟩
    exact isClosed_Ici.mem_of_tendsto hcont.tendsto h'
  have hu : (11:ℝ) ∈ Icc (11:ℝ) 12 := by norm_num
  have hneg : level true (F 11 0) < 0 := by
    rw [h0 _ hu,(right_levels (p := pt 11 0 0) rfl (by norm_num [X,pt])).1]
    norm_num [X,Z,pt]
  have hle : 0 ≤ -d 11 := by
    have ha := (hd 11 hu).neg
    apply inward_derivative (g := fun t => -Y (F 11 t)) (by rw [h0 _ hu];simp [Y]) ha
    filter_upwards [hw,(hc _ hu).tendsto.eventually
      ((isOpen_lt (level_cont true) continuous_const).eventually_mem hneg)] with t ht ht'
    rcases ht with hl|hr
    · exact (hl.2.not_lt ht').elim
    · simpa only [sgn,Bool.false_eq_true,ite_false,neg_one_mul] using hr.1
  exact le_antisymm (neg_nonneg.mp hle) hnn

end Opt
