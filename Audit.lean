module

public import Fiber

/-!
# An optical fiber with eccentric apertures

All definitions needed to read the statements are local. Positions and
velocities are triples ((x,y),z) of reals. Their Euclidean dot product is
written out. The product topology and Lebesgue measure on these triples
are the standard ones. Directions use Mathlib's area measure on the actual
Euclidean unit sphere.

The upper and lower half-tori have separate smooth lateral walls. Both
ends are annuli in y = 0. Each has a reentrant inner rim. The artificial
end reflection in the closed return map is discarded at the first exit.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open MeasureTheory Set Function Filter Topology Real
open scoped ENNReal

/-- All conclusions below are for one fixed Euclidean first-hit system.
There are no hypotheses about regularity of trajectories, stationarity,
the existence of the billiard map, or the choice of its measure. -/
theorem optical_fiber :
    let D := ℝ × ℝ
    let E := D × ℝ
    let J := EuclideanSpace ℝ (Fin 3)
    let S := ↥(Metric.sphere (0 : J) 1)
    let xyz := fun x y z : ℝ => ((x,y),z)
    let x := fun p : E => p.1.1
    let y := fun p : E => p.1.2
    let z := fun p : E => p.2
    let coordinates := fun p : J => xyz (p 0) (p 1) (p 2)
    let dir := fun v : S => coordinates v.val
    let sky := (volume : Measure J).toSphere
    let ω := sky.map dir
    let dot := fun n v : E => x n*x v + y n*y v + z n*z v
    -- true labels the upper pipe or the right end, false the lower pipe
    -- or left end, according to which object is being indexed.
    let a := fun i : Bool => if i then (0 : ℝ) else 1
    let b := fun i : Bool => if i then (10 : ℝ) else 9
    let d := fun i : Bool => if i then (4 : ℝ) else 1
    let sign := fun i : Bool => if i then (1 : ℝ) else -1
    let r := fun (i : Bool) (p : E) => √((x p-a i)^2 + y p^2)
    let L := fun (i : Bool) (p : E) => (r i p - b i)^2 + z p^2 - d i^2
    let G := fun (i : Bool) (p : E) =>
      ((x p-a i)^2 + y p^2 + z p^2 + b i^2 - d i^2)^2 -
        4*b i^2*((x p-a i)^2 + y p^2)
    let solid := fun i => {p : E | 0 ≤ sign i*y p ∧ L i p ≤ 0}
    let cell := fun i => {p : E | 0 < sign i*y p ∧ L i p < 0}
    let sheet := fun i => {p : E | 0 ≤ sign i*y p ∧ L i p = 0}
    let wall := fun i => {p : E | 0 < sign i*y p ∧ L i p = 0}
    let V := solid true ∪ solid false
    let U := cell true ∪ cell false
    let walls := sheet true ∪ sheet false
    let gate := {p : E | y p = 0 ∧ L false p < 0}
    let ends := {p : E | y p = 0 ∧ L true p ≤ 0 ∧ 0 ≤ L false p}
    let plate := fun u : D => xyz u.1 0 u.2
    let port := fun i : Bool => {u : D |
      (u.1 - (if i then 10 else -10))^2 + u.2^2 ≤ 16 ∧
      1 ≤ (u.1 - (if i then 10 else -8))^2 + u.2^2}
    let F := fun i => plate '' port i
    let normal := fun (i : Bool) (p : E) => xyz
      ((r i p-b i)*(x p-a i)/r i p) ((r i p-b i)*y p/r i p) (z p)
    let unit := fun i p => (d i)⁻¹ • normal i p
    -- Record crossings of the open internal disks as events. The cell
    -- containing the flight is determined by the sign of y in its interior.
    let τ := fun w : E × E => sInf {t : ℝ | 0 < t ∧ w.1 + t • w.2 ∉ U}
    let hit := fun w : E × E => w.1 + τ w • w.2
    let flip := fun w : E × E => (hit w, -w.2)
    let back := fun w : E × E => (hit (w.1,-w.2), w.2)
    let ey := xyz 0 1 0
    let n := fun p : E => if y p = 0 then
        (if L false p < 0 then (0 : E) else ey)
      else if 0 < y p then normal true p else normal false p
    -- Spin reverses a vector and then reflects it. With zero normal it
    -- only reverses, so the velocity across an open passage is unchanged.
    let spin := fun m v : E => -v + (2*dot m v / dot m m) • m
    let T := fun w : E × E => (hit w, spin (n (hit w)) (-w.2))
    let ang := fun (i : Bool) (p : E) => xyz (-y p) (x p-a i) 0
    let flight := fun w : E × E =>
      let v := w.2
      let q := hit w
      dot v v = 1 ∧ y v ≠ 0 ∧
      (∀ i, dot (ang i w.1) v ≠ 0 ∧ dot (ang i q) v ≠ 0) ∧
      0 < τ w ∧ (∀ t ∈ Ioo 0 (τ w), w.1 + t • v ∈ U) ∧ q ∉ U ∧
      ((∃ i : Bool, q ∈ wall i ∧ dot (unit i q) (unit i q) = 1 ∧
          0 < dot (unit i q) v ∧ T w = (q, v - (2*dot (unit i q) v) • unit i q)) ∨
       (q ∈ gate ∧ T w = (q,v)) ∨
       (q ∈ ends ∧ L true q < 0 ∧ 0 < L false q ∧ y v < 0 ∧
          T w = (q, xyz (x v) (-y v) (z v))))
    let regular := fun w => ∀ k : ℕ, flight (T^[k] w)
    let exitAt := fun w (k : ℕ) => (T^[k+1] w).1 ∈ ends ∧
      ∀ j : ℕ, j < k → (T^[j+1] w).1 ∉ ends
    -- Surface flux is the parameter area weighted by the absolute
    -- Jacobian of (u,t) ↦ P(u)+tv and restricted to inward chords.
    let angles := Ioo (0 : ℝ) π ×ˢ Ioc (-π) π
    let radius := fun (i : Bool) (t : ℝ) => b i + d i*cos t
    let P := fun (i : Bool) (u : D) => xyz (a i + radius i u.2*cos u.1)
      (sign i*(radius i u.2*sin u.1)) (d i*sin u.2)
    let σ := Measure.sum
      ![((volume : Measure D).restrict {u | L true (plate u) ≤ 0}).map plate,
        ((volume : Measure D).restrict angles).map (P true),
        ((volume : Measure D).restrict angles).map (P false)]
    let areaVector := fun p => if y p = 0 then ey else if 0 < y p
      then r true p • normal true p else r false p • normal false p
    let ν := (σ.prod ω).withDensity (fun w => if 0 < τ w
      then ENNReal.ofReal |dot (areaVector w.1) w.2| else 0)
    let inlet := fun i => ((volume : Measure D).restrict (port i)).prod
      (sky.restrict {v | 0 < y (dir v)})
    -- Geometry, with disjoint end figures and disjoint smooth sheets.
    IsCompact V ∧ closure (interior V) = V ∧ IsPathConnected (interior V) ∧
    0 < (volume : Measure E) V ∧ interior V = U ∪ gate ∧
    frontier V = (F true ∪ F false) ∪ walls ∧ ends = F true ∪ F false ∧
    Disjoint (F true) (F false) ∧ Disjoint (sheet true) (sheet false) ∧
    (¬ ∃ f : J → J, Isometry f ∧
       f '' (coordinates ⁻¹' F false) = coordinates ⁻¹' F true) ∧
    (∀ i, IsCompact (port i) ∧ IsPathConnected (port i) ∧
       IsPathConnected (interior (port i)) ∧ closure (interior (port i)) = port i ∧
       (volume : Measure D) (port i) = ENNReal.ofReal (15 * π) ∧
       ∀ p ∈ frontier (port i), ∃ e : OpenPartialHomeomorph D D,
         p ∈ e.source ∧ ContDiff ℝ ⊤ (⇑e) ∧ ContDiffAt ℝ ⊤ (⇑e.symm) (e p) ∧
         (e p).2 = 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ port i ↔ (e q).2 ≤ 0) ∧
    (∀ i, IsPathConnected (sheet i) ∧ IsClosed (sheet i) ∧ ContDiff ℝ ⊤ (G i) ∧
       (∀ p, (G i p = 0 ↔ L i p = 0) ∧ (G i p < 0 ↔ L i p < 0)) ∧
       ∀ p ∈ sheet i,
         (∃ e : OpenPartialHomeomorph E E, p ∈ e.source ∧ ContDiff ℝ ⊤ (⇑e) ∧
           ContDiffAt ℝ ⊤ (⇑e.symm) (e p) ∧ (x (e p) = 0 ↔ y p = 0) ∧
           ∀ᶠ q in 𝓝 p, q ∈ walls ↔ 0 ≤ x (e q) ∧ z (e q) = 0) ∧
         dot (unit i p) (unit i p) = 1 ∧ (y p = 0 → y (unit i p) = 0) ∧
         0 < 8*b i*r i p*d i ∧
         ∀ v, fderiv ℝ (G i) p v = (8*b i*r i p*d i)*dot (unit i p) v) ∧
    -- Invariance, chord disintegration and the entire regular event orbit.
    (IsFiniteMeasure ν ∧ 0 < ν univ ∧ MeasurePreserving T ν ν ∧
      MeasurePreserving flip ν ν ∧
      (((volume : Measure E).restrict U).prod ω).map back =
        ν.withDensity (fun w => ENNReal.ofReal (τ w)) ∧
      ∀ᵐ w ∂ν, (w.1 ∈ frontier U ∧ (y w.1 = 0 → L true w.1 < 0 ∧ L false w.1 ≠ 0)) ∧
        dot (areaVector w.1) w.2 ≠ 0 ∧ regular w ∧ ∃ k : ℕ, exitAt w k ∧
        ∀ i : Bool, w.1 ∈ F i → (T^[k+1] w).1 ∈ F (!i)) ∧
    -- Raw plane Lebesgue measure times ordinary inward spherical area.
    (∀ i : Bool, 0 < inlet i univ ∧
      ∀ᵐ h ∂inlet i, let w := (plate h.1,dir h.2)
        L true w.1 < 0 ∧ 0 < L false w.1 ∧ 0 < y w.2 ∧
        regular w ∧ ∃ k : ℕ, exitAt w k ∧ (T^[k+1] w).1 ∈ F (!i)) ∧
    -- Raw three-dimensional Lebesgue measure times spherical area.
    (∀ᵐ h ∂((volume : Measure E).restrict V).prod sky,
      let w := (h.1,dir h.2)
      h.1 ∈ interior V ∧ regular w ∧ ∃ k : ℕ, exitAt w k) := by
  intro D E J S xyz x y z coordinates dir sky ω dot a b d sign r L G solid cell sheet wall
    V U walls gate ends plate port F normal unit τ hit flip back ey n spin T ang flight
    regular exitAt angles radius P σ areaVector ν inlet
  have hT : T = Opt.step := by rfl
  have hf : flight = Opt.flightOK := by rfl
  have hr : regular = Opt.regularRay := by
    unfold regular
    rw [hT,hf]
    rfl
  have he : exitAt = Opt.firstExit := by
    unfold exitAt
    rw [hT]
    rfl
  have hm : ν = Opt.explicitFlux := by rfl
  rw [hr,he,hT,hm]
  exact ⟨Opt.compact_V,Opt.body_regular,Opt.body_connected,Opt.positive_V,
    Opt.interior_V,Opt.boundary_label,Opt.partition_ends,Opt.port_disjoint,
    Opt.wall_separation,Opt.no_isometry,Opt.port_certificate,Opt.wall_certificate,
    Opt.measure_certificate,Opt.inlet_certificate,Opt.escape⟩

#print axioms optical_fiber

/-- A regular product slicing, orthogonal or otherwise, would already
give a collar on the radial segment x ∈ [11,12] of the right end.
Its inner endpoint would stay on the reflecting wall and its velocity
would be transverse to y = 0. Even a one-sided family with only the
following restricted regularity must have zero transverse speed there. -/
theorem no_regular_end_collar :
    let E := (ℝ × ℝ) × ℝ
    let Y := fun p : E => p.1.2
    let L := fun (i : Bool) (p : E) =>
      (√((p.1.1 - (if i then 0 else 1))^2 + Y p^2) - (if i then 10 else 9))^2 +
        p.2^2 - (if i then 4 else 1 : ℝ)^2
    let sign := fun i : Bool => if i then (1:ℝ) else -1
    let solid := fun i => {p : E | 0 ≤ sign i*Y p ∧ L i p ≤ 0}
    let sheet := fun i => {p : E | 0 ≤ sign i*Y p ∧ L i p = 0}
    ∀ (f : ℝ → ℝ → E) (d : ℝ → ℝ),
      (∀ x ∈ Icc (11:ℝ) 12, f x 0 = ((x,0),0)) →
      (∀ x ∈ Icc (11:ℝ) 12, ContinuousWithinAt (f x) (Ioi 0) 0) →
      (∀ x ∈ Icc (11:ℝ) 12, ∀ᶠ t in 𝓝[>] (0:ℝ), f x t ∈ solid true ∪ solid false) →
      (∀ x ∈ Icc (11:ℝ) 12, HasDerivWithinAt (fun t => Y (f x t)) (d x) (Ioi 0) 0) →
      ContinuousWithinAt d (Ioi 11) 11 →
      (∀ᶠ t in 𝓝[>] (0:ℝ), f 11 t ∈ sheet true ∪ sheet false) →
      d 11 = 0 := by
  intro E Y L sign solid sheet
  exact Opt.rim_obstruction

#print axioms no_regular_end_collar

/-- Stronger than an obstruction to orthogonal planes. There is no
full-rank product chart at the inner rim, even without requiring planar
slices. The chart starts at the identity parametrization of the end.
The last coordinate is the slice parameter. -/
theorem no_regular_product_slicing :
    let D := ℝ × ℝ
    let E := D × ℝ
    let Y := fun p : E => p.1.2
    let L := fun (i : Bool) (p : E) =>
      (√((p.1.1 - (if i then 0 else 1))^2 + Y p^2) - (if i then 10 else 9))^2 +
        p.2^2 - (if i then 4 else 1 : ℝ)^2
    let sign := fun i : Bool => if i then (1:ℝ) else -1
    let solid := fun i => {p : E | 0 ≤ sign i*Y p ∧ L i p ≤ 0}
    let sheet := fun i => {p : E | 0 ≤ sign i*Y p ∧ L i p = 0}
    let A := {u : D | (u.1-10)^2 + u.2^2 ≤ 16 ∧ 1 ≤ (u.1-10)^2 + u.2^2}
    ¬ ∃ f : E → E,
      (∀ u ∈ A, f (u,0) = ((u.1,0),u.2)) ∧
      (∀ u ∈ A, DifferentiableAt ℝ f (u,0)) ∧
      ContinuousAt (fderiv ℝ f) ((11,0),0) ∧
      (∀ u ∈ A, ∀ᶠ t in 𝓝[>] (0:ℝ), f (u,t) ∈ solid true ∪ solid false) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), f ((11,0),t) ∈ sheet true ∪ sheet false) ∧
      Surjective (fderiv ℝ f ((11,0),0)) := by
  intro D E Y L sign solid sheet A
  rintro ⟨f,h0,hd,hc,hv,hw,hs⟩
  exact Opt.no_product f h0 hd hc hv hw hs

#print axioms no_regular_product_slicing
