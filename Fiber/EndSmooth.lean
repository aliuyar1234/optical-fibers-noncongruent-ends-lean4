module

public import Fiber.Smooth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def circleLevel (a r c : ℝ) (u : D) : ℝ := c * ((u.1-a)^2+u.2^2-r)

def endChart (s : Set D) (p : D) : Prop :=
  ∃ e : OpenPartialHomeomorph D D, p ∈ e.source ∧ ContDiff ℝ ⊤ (⇑e) ∧
    ContDiffAt ℝ ⊤ (⇑e.symm) (e p) ∧ (e p).2 = 0 ∧
    ∀ᶠ q in 𝓝 p, q ∈ s ↔ (e q).2 ≤ 0

theorem circle_chart (a r c : ℝ) (hr : 0 < r) (hc : c ≠ 0) {s : Set D} {p : D}
    (hp : (p.1-a)^2 + p.2^2 = r)
    (hs : ∀ᶠ q in 𝓝 p, q ∈ s ↔ circleLevel a r c q ≤ 0) : endChart s p := by
  have hd : ContDiff ℝ ⊤ (circleLevel a r c) := by unfold circleLevel; fun_prop
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const a
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have he := ((((hx.pow 2).add (hy.pow 2)).sub_const r).const_mul c)
  have hz : circleLevel a r c p = 0 := by unfold circleLevel; rw [hp,sub_self,mul_zero]
  let A := fderiv ℝ (circleLevel a r c) p
  have heA : HasFDerivAt (circleLevel a r c) A p :=
    ((hd.differentiable (by simp)) p).hasFDerivAt
  have hA (v : D) (h : A v = 0) : (p.1-a)*v.1+p.2*v.2 = 0 := by
    have hh := heA.unique he
    rw [hh] at h
    simp at h
    rw [← mul_add] at h
    have h' := (mul_eq_zero.mp h).resolve_left hc
    linarith
  by_cases hu : p.1-a = 0
  · have hv : p.2 ≠ 0 := by intro h; rw [h,hu] at hp; nlinarith
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk heA
    have h2 : ContDiff ℝ ⊤ (fun q : D => (q.1,circleLevel a r c q)) := contDiff_fst.prodMk hd
    obtain ⟨e,heq,hm,hd'⟩ := chart_of_derivative h2 h1 (by
      intro v h
      have h' := hA v (congrArg Prod.snd h)
      rw [hu,zero_mul,zero_add] at h'
      have h0 : v.1 = 0 := congrArg Prod.fst h
      exact Prod.ext h0 ((mul_eq_zero.mp h').resolve_left hv))
    refine ⟨e,hm,by rw [heq]; exact h2,hd',?_,?_⟩
    · rw [heq]; exact hz
    · rw [heq]; exact hs
  · have h1 := hy.prodMk heA
    have h2 : ContDiff ℝ ⊤ (fun q : D => (q.2,circleLevel a r c q)) := contDiff_snd.prodMk hd
    obtain ⟨e,heq,hm,hd'⟩ := chart_of_derivative h2 h1 (by
      intro v h
      have h' := hA v (congrArg Prod.snd h)
      have h0 : v.2 = 0 := congrArg Prod.fst h
      rw [h0,mul_zero,add_zero] at h'
      exact Prod.ext ((mul_eq_zero.mp h').resolve_left hu) h0)
    refine ⟨e,hm,by rw [heq]; exact h2,hd',?_,?_⟩
    · rw [heq]; exact hz
    · rw [heq]; exact hs

def planarSq (a : ℝ) (u : D) : ℝ := (u.1-a)^2+u.2^2

theorem planar_cont (a : ℝ) : Continuous (planarSq a) := by unfold planarSq; fun_prop

theorem port_iff (i : Bool) (u : D) : u ∈ port i ↔
    planarSq (bigCenter i) u ≤ 16 ∧ 1 ≤ planarSq (smallCenter i) u := Iff.rfl

theorem hole_strict {i : Bool} {u : D} (h : planarSq (smallCenter i) u ≤ 1) :
    planarSq (bigCenter i) u < 16 := by
  unfold planarSq at *
  cases i <;> norm_num [bigCenter,smallCenter] at h ⊢
  · have hx : u.1 ≤ -7 := by nlinarith [sq_nonneg u.2]
    linarith
  · linarith

theorem port_closed (i : Bool) : IsClosed (port i) :=
  (isClosed_le (planar_cont (bigCenter i)) (continuous_const (y := (16 : ℝ)))).inter
    (isClosed_le (continuous_const (y := (1 : ℝ))) (planar_cont (smallCenter i)))

theorem port_compact (i : Bool) : IsCompact (port i) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨port_closed i,plate_bounded.subset (fun _ h => (plate_ends h).1.2.1)⟩

theorem port_interior {i : Bool} {p : D} (hu : planarSq (bigCenter i) p < 16)
    (hl : 1 < planarSq (smallCenter i) p) : p ∈ interior (port i) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [((planar_cont _).tendsto p).eventually (gt_mem_nhds hu),
    ((planar_cont _).tendsto p).eventually (lt_mem_nhds hl)] with q h1 h2
  exact ⟨le_of_lt h1,le_of_lt h2⟩

theorem port_chart (i : Bool) (p : D) (h : p ∈ frontier (port i)) : endChart (port i) p := by
  rw [(port_closed i).frontier_eq] at h
  obtain ⟨hu,hl⟩ := (port_iff i p).mp h.1
  rcases hu.eq_or_lt with he|hu
  · have hb : 1 < planarSq (smallCenter i) p :=
      lt_of_not_ge (fun hh => he.not_lt (hole_strict hh))
    apply circle_chart (bigCenter i) 16 1 (by norm_num) one_ne_zero he
    filter_upwards [((planar_cont _).tendsto p).eventually (lt_mem_nhds hb)] with q hq
    change 1 < planarSq (smallCenter i) q at hq
    rw [port_iff,and_iff_left hq.le,circleLevel,one_mul,sub_nonpos]
    exact Iff.rfl
  · have he := le_antisymm (le_of_not_gt fun h' => h.2 (port_interior hu h')) hl
    apply circle_chart (smallCenter i) 1 (-1) one_pos (by norm_num) he
    filter_upwards [((planar_cont _).tendsto p).eventually (gt_mem_nhds hu)] with q hq
    change planarSq (bigCenter i) q < 16 at hq
    rw [port_iff,and_iff_right hq.le,circleLevel,neg_one_mul,neg_nonpos,sub_nonneg]
    exact Iff.rfl

theorem endChart.regular {s : Set D} {p : D} (h : endChart s p) :
    p ∈ closure (interior s) := by
  obtain ⟨e,hp,he,_,h0,hh⟩ := h
  let f := fun t : ℝ => e.symm ((e p).1,-t)
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 p) := by
    apply (e.tendsto_symm hp).comp
    have hcont : Continuous (fun t : ℝ => ((e p).1,-t)) := by fun_prop
    have hr : ((e p).1,-(0:ℝ)) = e p := Prod.ext rfl (by rw [h0,neg_zero])
    exact (hcont.tendsto' 0 _ hr).mono_left nhdsWithin_le_nhds
  have htar : ∀ᶠ t in 𝓝[>] (0:ℝ), ((e p).1,-t) ∈ e.target := by
    have hcont : Continuous (fun t : ℝ => ((e p).1,-t)) := by fun_prop
    have hr : ((e p).1,-(0:ℝ)) = e p := Prod.ext rfl (by rw [h0,neg_zero])
    exact ((hcont.tendsto' 0 _ hr).mono_left nhdsWithin_le_nhds).eventually
      (e.open_target.eventually_mem (e.map_source hp))
  apply mem_closure_of_tendsto ht
  filter_upwards [ht.eventually hh.eventually_nhds,htar,self_mem_nhdsWithin] with t hs het ht'
  have hn : (e (f t)).2 < 0 := by
    unfold f
    rw [e.right_inv het]
    exact neg_lt_zero.mpr ht'
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hs,(he.continuous.snd.tendsto (f t)).eventually (gt_mem_nhds hn)]
    with q hq hq'
  exact hq.mpr (le_of_lt hq')

theorem port_regular (i : Bool) : closure (interior (port i)) = port i := by
  refine le_antisymm (closure_minimal interior_subset (port_closed i)) ?_
  intro p h
  by_cases hi : p ∈ interior (port i)
  · exact subset_closure hi
  · exact (port_chart _ _ ⟨subset_closure h,hi⟩).regular

end Opt
