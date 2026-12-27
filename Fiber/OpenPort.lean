module

public import Fiber.Area

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real Metric

namespace Opt

theorem reach_middle (a b x : ℂ) (h : dist b a ≤ 2)
    (hx : x ∈ ball a 4 \ closedBall b 1) :
    ∃ y ∈ sphere b (3/2), JoinedIn (ball a 4 \ closedBall b 1) x y := by
  have ha := hx.1
  have hb : 1 < ‖x-b‖ := by simpa [mem_closedBall,dist_eq_norm] using hx.2
  have hpos : 0 < ‖x-b‖ := one_pos.trans hb
  let c := (3/2:ℝ) / ‖x-b‖
  let y := b + c • (x-b)
  have he : y - b = c • (x-b) := add_sub_cancel_left _ _
  have hc : 0 < c := div_pos (by norm_num) hpos
  have hy : y ∈ sphere b (3/2) := by
    rw [mem_sphere,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hc.le]
    exact div_mul_cancel₀ _ hpos.ne'
  refine ⟨y,hy,JoinedIn.of_segment_subset ?_⟩
  have hya : y ∈ ball a 4 := mem_ball.mpr (by linarith [dist_triangle y b a,mem_sphere.mp hy])
  have hseg := (convex_ball a 4).segment_subset ha hya
  intro z hz
  refine ⟨hseg hz,?_⟩
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  have hu : s • x + t • y - b = (s+t*c) • (x-b) := by
    rw [add_smul,mul_smul,← he,smul_sub,smul_sub]
    have eq : s • b + t • b = b := by rw [← add_smul,hst,one_smul]
    rw [← add_sub_add_comm,eq]
  rw [mem_closedBall,dist_eq_norm,hu,norm_smul,Real.norm_of_nonneg
    (add_nonneg hs (mul_nonneg ht hc.le)),add_mul,mul_assoc]
  have eq : c * ‖x-b‖ = 3/2 := div_mul_cancel₀ _ hpos.ne'
  rw [eq]
  apply not_le_of_gt
  rcases hs.eq_or_lt with he|hl
  · rw [← he,zero_mul,zero_add]
    linarith
  · nlinarith [mul_pos hl (sub_pos.mpr hb)]

theorem port_open_connected (i : Bool) : IsPathConnected (interior (port i)) := by
  let a : ℂ := bigCenter i
  let b : ℂ := smallCenter i
  have h : dist b a ≤ 2 := center_bound i
  have hs : IsPathConnected (sphere b (3/2)) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ (by norm_num)
  have hs' : sphere b (3/2) ⊆ ball a 4 \ closedBall b 1 := by
    intro x hx
    rw [mem_sphere] at hx
    rw [Set.mem_sdiff,mem_ball,mem_closedBall]
    constructor <;> linarith [dist_triangle x b a]
  have ht : IsPathConnected (ball a 4 \ closedBall b 1) := by
    apply isPathConnected_iff.mpr
    refine ⟨hs.nonempty.mono hs',?_⟩
    intro x hx y hy
    obtain ⟨u,hu,hxu⟩ := reach_middle a b x h hx
    obtain ⟨v,hv,hyv⟩ := reach_middle a b y h hy
    exact hxu.trans (((hs.joinedIn u hu v hv).mono hs').trans hyv.symm)
  let e := Complex.equivRealProdCLM.toHomeomorph
  have he : e ⁻¹' port i = closedBall a 4 \ ball b 1 := complex_port i
  rw [← e.surjective.image_preimage (port i),he,← e.image_interior,
    sdiff_eq,interior_inter,interior_closedBall',interior_compl,closure_ball b one_ne_zero]
  exact ht.image e.continuous

end Opt
