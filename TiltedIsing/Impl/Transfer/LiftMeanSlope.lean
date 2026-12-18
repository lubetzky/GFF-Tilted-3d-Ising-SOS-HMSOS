-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftGeometry
public import TiltedIsing.Impl.Dimers.ExternalAdapters

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Mean slope of the stationary lozenge lift

The mean-slope step of the proof of Lemma 6.5 [`lem:positive-density-proper-lift`].  The probability carrier is the
existing whole-plane perfect honeycomb matching.  Its density at an orientation
is the probability that the lozenge anchored at the origin has that orientation;
translation invariance identifies this with the mean area fraction because each
anchored lozenge has unit area.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- A real diagonal coordinate associated to an integer lattice vector. -/
def diagonalPointOfHexCoord (k : HexCoord) : DiagonalPoint :=
  ((k.1 : ℝ), (k.2 : ℝ))

/-- A stationary ergodic law of plane lozenge matchings with positive
orientation densities. Measurability, integrability, and translation covariance
of its canonical lift are proved below rather than assumed as law fields. -/
structure StationaryErgodicLozengeLaw where
  measure : Measure PlaneHoneycombMatching
  probability : IsProbabilityMeasure measure
  stationary_integral : ∀ (k : HexCoord) (g : PlaneHoneycombMatching → ℝ),
    Integrable g measure →
      (∫ M, g (translatePlaneMatching (-k) M) ∂measure) = ∫ M, g M ∂measure
  stationary_set : ∀ (k : HexCoord) (A : Set PlaneHoneycombMatching),
    MeasurableSet A →
      measure ((translatePlaneMatching (-k)) ⁻¹' A) = measure A
  ergodic : ∀ (A : Set PlaneHoneycombMatching), MeasurableSet A →
    (∀ k : HexCoord, (translatePlaneMatching (-k)) ⁻¹' A = A) →
      measure A = 0 ∨ measure Aᶜ = 0
  density_positive : ∀ i : Fin 3,
    0 < measure.real {M : PlaneHoneycombMatching |
      M.val (blackVertex (0, 0)) = i}

/-- The orientation density of a stationary plane lozenge law.  It is the
probability of the orientation at the black-triangle anchor at the origin. -/
noncomputable def lozengeOrientationDensity (L : StationaryErgodicLozengeLaw)
    (i : Fin 3) : ℝ :=
  L.measure.real {M : PlaneHoneycombMatching | M.val (blackVertex (0, 0)) = i}

/-- The expectation of the normalized diagonal lift at a diagonal coordinate. -/
noncomputable def meanDiagonalLift (L : StationaryErgodicLozengeLaw)
    (t : DiagonalPoint) : ℝ :=
  ∫ M, diagonalLiftHeight M t ∂L.measure

/-- The two mean lattice slopes, in the coordinates of the source. -/
noncomputable def meanLiftSlope (L : StationaryErgodicLozengeLaw) : ℝ × ℝ :=
  (∫ M, diagonalLiftHeight M (1, 0) - diagonalLiftHeight M (0, 0) ∂L.measure,
    ∫ M, diagonalLiftHeight M (0, 1) - diagonalLiftHeight M (0, 0) ∂L.measure)

/-- The stationary lift cocycle based at a real diagonal point. -/
noncomputable def diagonalLiftIncrement (M : PlaneHoneycombMatching) (t : DiagonalPoint)
    (k : HexCoord) : ℝ :=
  diagonalLiftHeight M (t + diagonalPointOfHexCoord k) - diagonalLiftHeight M t

/-- Integer points of the canonical real lift agree with the normalized integer
matching height.  This is the face-center normalization in
`LiftGeometry.lean`. -/
theorem diagonalLiftHeight_integer
    (M : PlaneHoneycombMatching) (p : HexCoord) :
    diagonalLiftHeight M (diagonalPointOfHexCoord p) =
      (matchingHeight M p : ℝ) := by
  let c := matchingCube p (matchingHeight M p)
  let x : Fin 3 → ℝ := fun i => (cubeCoord c i : ℝ) + 1/2
  have hor : M.val (blackVertex p) = 0 ∨ M.val (blackVertex p) = 1 ∨
      M.val (blackVertex p) = 2 := by omega
  have hface : OnCubeFace (matchingFaceCube M p) (M.val (blackVertex p)) x := by
    rcases hor with h0 | h1 | h2
    · have hc : matchingFaceCube M p = c := by
        simp [c, matchingFaceCube, matchingCube, h0, unitVec]
      rw [hc, h0]
      unfold OnCubeFace x c matchingCube
      constructor
      · simp [cubeCoord]
      · intro k hk
        fin_cases k <;> simp [cubeCoord] at * <;> norm_num at * <;> omega
    · have hc : matchingFaceCube M p = (p.1 + matchingHeight M p + 1,
          p.2 + matchingHeight M p, matchingHeight M p) := by
        simp [c, matchingFaceCube, matchingCube, h1, unitVec]
      rw [hc, h1]
      unfold OnCubeFace x c matchingCube
      constructor
      · simp [cubeCoord]
      · intro k hk
        fin_cases k <;> simp [cubeCoord] at * <;> norm_num at * <;> omega
    · have hc : matchingFaceCube M p = (p.1 + matchingHeight M p + 1,
          p.2 + matchingHeight M p + 1, matchingHeight M p) := by
        simp [c, matchingFaceCube, matchingCube, h2, unitVec]
      rw [hc, h2]
      unfold OnCubeFace x c matchingCube
      constructor
      · simp [cubeCoord]
      · intro k hk
        fin_cases k <;> simp [cubeCoord] at * <;> norm_num at * <;> omega
  have hsurf : OnSteppedSurface (matchingSurface M) x :=
    ⟨matchingFaceCube M p, M.val (blackVertex p),
      matchingFaceCube_surface M p, hface⟩
  have hproj : diagonalCoordinates x = diagonalPointOfHexCoord p := by
    ext <;> simp [x, c, matchingCube, diagonalCoordinates, cubeCoord,
      diagonalPointOfHexCoord]
  have hpoint := diagonalSurfacePoint_spec M (diagonalPointOfHexCoord p)
  have heq := steppedSurface_projection_injective (matchingSurface_monotone M)
    hpoint.1 hsurf (hpoint.2.trans hproj.symm)
  unfold diagonalLiftHeight
  rw [heq]
  simp [x, c, matchingCube, cubeCoord]

private theorem measurable_matchingEastStep (p : HexCoord) :
    Measurable (fun M : PlaneHoneycombMatching => matchingEastStep M p) := by
  unfold matchingEastStep
  exact (measurable_of_countable (fun i : Fin 3 => if i = 0 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe)

private theorem measurable_matchingNorthStep (p : HexCoord) :
    Measurable (fun M : PlaneHoneycombMatching => matchingNorthStep M p) := by
  unfold matchingNorthStep
  exact (measurable_of_countable (fun i : Fin 3 => if i = 1 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (whiteVertex p)).comp measurable_subtype_coe)

private theorem measurable_integerIntegral (f : ℤ → PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, Measurable (f z)) (z : ℤ) :
    Measurable (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => simpa using
      (measurable_const : Measurable (fun _ : PlaneHoneycombMatching => (0 : ℤ)))
  | succ z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (z + 1)) =
          fun M => integerIntegral (fun q => f q M) z + f z M := by
        funext M
        exact integerIntegral_step (fun q => f q M) z
      rw [hrec]
      exact ih.add (hf z)
  | pred z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (-(z : ℤ) - 1)) =
          fun M => integerIntegral (fun q => f q M) (-(z : ℤ)) - f (-(z : ℤ) - 1) M := by
        funext M
        have hh := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
        have hidx : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
        rw [hidx] at hh
        omega
      rw [hrec]
      exact ih.sub (hf (-(z : ℤ) - 1))

private theorem measurable_matchingHeight (p : HexCoord) :
    Measurable (fun M : PlaneHoneycombMatching => matchingHeight M p) := by
  unfold matchingHeight
  exact (measurable_integerIntegral
      (fun y M => matchingNorthStep M (0, y))
      (fun y => measurable_matchingNorthStep (0, y)) p.2).add
    (measurable_integerIntegral
      (fun x M => matchingEastStep M (x, p.2))
      (fun x => measurable_matchingEastStep (x, p.2)) p.1)

/-- Every fixed orientation event is a cylinder event of the product matching
carrier (the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]). -/
theorem orientation_event_measurable (v : HexVertex) (i : Fin 3) :
    MeasurableSet {M : PlaneHoneycombMatching | M.val v = i} := by
  exact (measurableSet_singleton i).preimage
    ((measurable_pi_apply v).comp measurable_subtype_coe)

private theorem measurable_diagonalFaceHeight (p : HexCoord) (t : DiagonalPoint) :
    Measurable (fun M : PlaneHoneycombMatching => diagonalFaceHeight M p t) := by
  let o : PlaneHoneycombMatching → Fin 3 := fun M => M.val (blackVertex p)
  have ho : Measurable o := (measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe
  have hh : Measurable (fun M : PlaneHoneycombMatching =>
      (matchingHeight M p : ℝ)) := by
    exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_matchingHeight p)
  have h0 : Measurable (fun M : PlaneHoneycombMatching =>
      ((p.1 + matchingHeight M p : ℤ) : ℝ) - t.1) := by
    have hsum : Measurable (fun M : PlaneHoneycombMatching =>
        p.1 + matchingHeight M p) := measurable_const.add (measurable_matchingHeight p)
    exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hsum).sub
      (measurable_const : Measurable fun _ : PlaneHoneycombMatching => t.1)
  have h1 : Measurable (fun M : PlaneHoneycombMatching =>
      ((p.2 + matchingHeight M p : ℤ) : ℝ) - t.2) := by
    have hsum : Measurable (fun M : PlaneHoneycombMatching =>
        p.2 + matchingHeight M p) := measurable_const.add (measurable_matchingHeight p)
    exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hsum).sub
      (measurable_const : Measurable fun _ : PlaneHoneycombMatching => t.2)
  unfold diagonalFaceHeight
  dsimp [o]
  have hEq0 : MeasurableSet {M : PlaneHoneycombMatching | M.val (blackVertex p) = 0} :=
    orientation_event_measurable (blackVertex p) 0
  have hEq1 : MeasurableSet {M : PlaneHoneycombMatching | M.val (blackVertex p) = 1} :=
    orientation_event_measurable (blackVertex p) 1
  have hEq0' : MeasurableSet {M : PlaneHoneycombMatching | o M = 0} := by simpa [o] using hEq0
  have hEq1' : MeasurableSet {M : PlaneHoneycombMatching | o M = 1} := by simpa [o] using hEq1
  exact Measurable.ite hEq0' h0 (Measurable.ite hEq1' h1 hh)

private theorem measurable_diagonalFaceHeight_white (p : HexCoord) (t : DiagonalPoint) :
    Measurable (fun M : PlaneHoneycombMatching =>
      diagonalFaceHeight M (honeycombWhiteNeighborCoord p (M.val (whiteVertex p))) t) := by
  classical
  let o : PlaneHoneycombMatching → Fin 3 := fun M => M.val (whiteVertex p)
  have ho : Measurable o := (measurable_pi_apply (whiteVertex p)).comp measurable_subtype_coe
  have heq (i : Fin 3) : MeasurableSet {M : PlaneHoneycombMatching | o M = i} := by
    simpa [o] using orientation_event_measurable (whiteVertex p) i
  have hbranch (i : Fin 3) : Measurable (fun M : PlaneHoneycombMatching =>
      diagonalFaceHeight M (honeycombWhiteNeighborCoord p i) t) :=
    measurable_diagonalFaceHeight (honeycombWhiteNeighborCoord p i) t
  have hpiece : Measurable (fun M : PlaneHoneycombMatching =>
      if h0 : o M = 0 then diagonalFaceHeight M (honeycombWhiteNeighborCoord p 0) t
      else if h1 : o M = 1 then diagonalFaceHeight M (honeycombWhiteNeighborCoord p 1) t
      else diagonalFaceHeight M (honeycombWhiteNeighborCoord p 2) t) := by
    exact Measurable.ite (heq 0) (hbranch 0)
      (Measurable.ite (heq 1) (hbranch 1) (hbranch 2))
  convert hpiece using 1
  funext M
  dsimp [o]
  split_ifs with h0 h1
  · simp [h0]
  · have h0' : M.val (whiteVertex p) = (1 : Fin 3) := h1
    simp [h0']
  · have h0' : M.val (whiteVertex p) = (2 : Fin 3) := by omega
    simp [h0']

private theorem diagonalLiftHeight_origin (M : PlaneHoneycombMatching) :
    diagonalLiftHeight M (0, 0) = 0 := by
  have h := diagonalLiftHeight_integer M (0, 0)
  have h00 : matchingHeight M (0, 0) = 0 := by
    change matchingHeight M 0 = 0
    exact matchingHeight_zero M
  simpa [diagonalPointOfHexCoord] using
    h.trans (congrArg (fun z : ℤ => (z : ℝ)) h00)

/-- The canonical lift is measurable in the matching variable.  For a fixed
diagonal point it lies in one of the two elementary triangles in its unit cell;
on each such triangle the exposed face-height formula depends on finitely many
matching coordinates. -/
theorem diagonalLiftHeight_measurable (t : DiagonalPoint) :
    Measurable (fun M : PlaneHoneycombMatching => diagonalLiftHeight M t) := by
  obtain ⟨v, hv⟩ := exists_mem_triangleRegion t
  rcases v with ⟨p, b⟩
  cases b
  · have hfun : (fun M : PlaneHoneycombMatching => diagonalLiftHeight M t) =
        fun M => diagonalFaceHeight M
          (honeycombWhiteNeighborCoord p (M.val (whiteVertex p))) t := by
      funext M
      let i := M.val (whiteVertex p)
      let q := honeycombWhiteNeighborCoord p i
      have hblack : M.val (blackVertex q) = i := by
        have h := M.choice_neighbor_iff (whiteVertex p) i
        simpa [q, lozengeNeighbor, whiteVertex] using h.mpr rfl
      have hcoord (j : Fin 3) :
          honeycombNeighborCoord (honeycombWhiteNeighborCoord p j) j = p := by
        fin_cases j <;> simp [honeycombWhiteNeighborCoord, honeycombNeighborCoord]
      have hwhite : t ∈ triangleRegion (whiteVertex p) := by
        simpa [whiteVertex] using hv
      have hwhite' : t ∈ triangleRegion (whiteVertex (honeycombNeighborCoord q i)) := by
        change t ∈ triangleRegion (whiteVertex
          (honeycombNeighborCoord (honeycombWhiteNeighborCoord p i) i))
        rw [hcoord i]
        exact hwhite
      exact diagonalFaceHeight_eq_on_white M q i t hblack hwhite'
    rw [hfun]
    exact measurable_diagonalFaceHeight_white p t
  · have hfun : (fun M : PlaneHoneycombMatching => diagonalLiftHeight M t) =
        fun M => diagonalFaceHeight M p t := by
      funext M
      exact diagonalFaceHeight_eq_on_black M p t (by simpa [blackVertex] using hv)
    rw [hfun]
    exact measurable_diagonalFaceHeight p t

private theorem cubeCoord_add (c d : ℤ × ℤ × ℤ) (i : Fin 3) :
    cubeCoord (c + d) i = cubeCoord c i + cubeCoord d i := by
  fin_cases i <;> simp [cubeCoord]

private theorem onCubeFace_translate {c d : ℤ × ℤ × ℤ} {i : Fin 3}
    {x : Fin 3 → ℝ} (hx : OnCubeFace c i x) :
    OnCubeFace (c + d) i (fun j => x j + (cubeCoord d j : ℝ)) := by
  change x i + (cubeCoord d i : ℝ) = (cubeCoord (c + d) i : ℝ) + 1/2 ∧
    ∀ j, j ≠ i → |(x j + (cubeCoord d j : ℝ)) - (cubeCoord (c + d) j : ℝ)| ≤ 1/2
  refine ⟨?_, ?_⟩
  · rw [hx.1, cubeCoord_add]
    push_cast
    ring
  · intro j hji
    have h := hx.2 j hji
    rw [cubeCoord_add]
    push_cast
    simpa only [add_sub_add_right_eq_sub] using h

private theorem onSteppedSurface_translate
    {σ τ : ℤ × ℤ × ℤ → Bool} (d : ℤ × ℤ × ℤ)
    (hστ : ∀ c, σ c = τ (c + d)) {x : Fin 3 → ℝ}
    (hx : OnSteppedSurface σ x) :
    OnSteppedSurface τ (fun i => x i + (cubeCoord d i : ℝ)) := by
  rcases hx with ⟨c, i, hc, hface⟩
  refine ⟨c + d, i, ?_, onCubeFace_translate hface⟩
  constructor
  · simpa only [hστ c] using hc.1
  · have h := hc.2
    rw [hστ (c + unitVec i)] at h
    convert h using 1
    congr 1
    ext <;> simp [unitVec] <;> ring

private theorem matchingHeight_translate_normalized
    (M : PlaneHoneycombMatching) (k p : HexCoord) :
    matchingHeight (translatePlaneMatching (-k) M) p =
      matchingHeight M (p + k) - matchingHeight M k := by
  let N := translatePlaneMatching (-k) M
  let f : HexCoord → ℤ := fun q => matchingHeight M (q + k) - matchingHeight M k
  have hzero : f 0 = 0 := by simp [f]
  have he : ∀ q, f (q + (1, 0)) = f q + matchingEastStep N q := by
    intro q
    have hstep : matchingEastStep N q = matchingEastStep M (q + k) := by
      simp [N, translatePlaneMatching, matchingEastStep, translateHex, blackVertex]
      rfl
    have hheight := matchingHeight_east M (q + k)
    have harg : q + (1, 0) + k = (q + k) + (1, 0) := by ext <;> simp <;> ring
    change matchingHeight M (q + (1, 0) + k) - matchingHeight M k =
      (matchingHeight M (q + k) - matchingHeight M k) + matchingEastStep N q
    rw [harg, hheight, hstep]
    ring
  have hn : ∀ q, f (q + (0, 1)) = f q + matchingNorthStep N q := by
    intro q
    have hstep : matchingNorthStep N q = matchingNorthStep M (q + k) := by
      simp [N, translatePlaneMatching, matchingNorthStep, translateHex, whiteVertex]
      rfl
    have hheight := matchingHeight_north M (q + k)
    have harg : q + (0, 1) + k = (q + k) + (0, 1) := by ext <;> simp <;> ring
    change matchingHeight M (q + (0, 1) + k) - matchingHeight M k =
      (matchingHeight M (q + k) - matchingHeight M k) + matchingNorthStep N q
    rw [harg, hheight, hstep]
    ring
  have h := matchingHeight_unique N f he hn p
  change f p = matchingHeight N p + f 0 at h
  rw [hzero, add_zero] at h
  simpa [N, f] using h.symm

private theorem matchingSurface_translate_normalized
    (M : PlaneHoneycombMatching) (k : HexCoord) (c : ℤ × ℤ × ℤ) :
    matchingSurface (translatePlaneMatching (-k) M) c =
      matchingSurface M (c + (k.1 + matchingHeight M k,
        k.2 + matchingHeight M k, matchingHeight M k)) := by
  have hp : diagProj (c + (k.1 + matchingHeight M k,
      k.2 + matchingHeight M k, matchingHeight M k)) = diagProj c + k := by
    ext <;> simp [diagProj] <;> ring
  simp only [matchingSurface, hp, matchingHeight_translate_normalized]
  change decide (c.2.2 ≤ matchingHeight M (diagProj c + k) - matchingHeight M k) =
    decide (c.2.2 + matchingHeight M k ≤ matchingHeight M (diagProj c + k))
  apply Bool.decide_congr
  omega

/-- The canonical lift obeys the geometric translation cocycle for every plane
matching and every lattice shift. -/
theorem diagonalLiftHeight_translate
    (M : PlaneHoneycombMatching) (k : HexCoord) (t : DiagonalPoint) :
    diagonalLiftHeight (translatePlaneMatching (-k) M) t =
      diagonalLiftHeight M (t + diagonalPointOfHexCoord k) -
        (matchingHeight M k : ℝ) := by
  let a := matchingHeight M k
  let d : ℤ × ℤ × ℤ := (k.1 + a, k.2 + a, a)
  let N := translatePlaneMatching (-k) M
  let x := diagonalSurfacePoint N t
  have hconfig (c : ℤ × ℤ × ℤ) : matchingSurface N c = matchingSurface M (c + d) := by
    simpa [N, d, a] using matchingSurface_translate_normalized M k c
  have hx : OnSteppedSurface (matchingSurface M) (fun i => x i + (cubeCoord d i : ℝ)) :=
    onSteppedSurface_translate d hconfig (diagonalSurfacePoint_spec N t).1
  have hproj : diagonalCoordinates (fun i => x i + (cubeCoord d i : ℝ)) =
      t + diagonalPointOfHexCoord k := by
    have hp := (diagonalSurfacePoint_spec N t).2
    have h0 := congrArg Prod.fst hp
    have h1 := congrArg Prod.snd hp
    change x 0 - x 2 = t.1 at h0
    change x 1 - x 2 = t.2 at h1
    have hd0 : (cubeCoord d 0 : ℝ) = (k.1 : ℝ) + (a : ℝ) := by
      simp [d, cubeCoord]
    have hd1 : (cubeCoord d 1 : ℝ) = (k.2 : ℝ) + (a : ℝ) := by
      simp [d, cubeCoord]
    have hd2 : (cubeCoord d 2 : ℝ) = (a : ℝ) := by
      simp [d, cubeCoord]
    ext
    · change (x 0 + (cubeCoord d 0 : ℝ)) -
        (x 2 + (cubeCoord d 2 : ℝ)) = t.1 + (k.1 : ℝ)
      rw [hd0, hd2]
      linarith
    · change (x 1 + (cubeCoord d 1 : ℝ)) -
        (x 2 + (cubeCoord d 2 : ℝ)) = t.2 + (k.2 : ℝ)
      rw [hd1, hd2]
      linarith
  have huniq := steppedSurface_projection_injective (matchingSurface_monotone M) hx
    (diagonalSurfacePoint_spec M (t + diagonalPointOfHexCoord k)).1
    (hproj.trans (diagonalSurfacePoint_spec M (t + diagonalPointOfHexCoord k)).2.symm)
  have hz := congrArg (fun y : Fin 3 → ℝ => y 2) huniq
  change x 2 + (cubeCoord d 2 : ℝ) = diagonalSurfacePoint M
    (t + diagonalPointOfHexCoord k) 2 at hz
  have hcoord : cubeCoord d 2 = a := by simp [d, cubeCoord]
  rw [hcoord] at hz
  unfold diagonalLiftHeight
  change x 2 - 1/2 =
    (diagonalSurfacePoint M (t + diagonalPointOfHexCoord k) 2 - 1/2) - (a : ℝ)
  push_cast at hz
  linarith

private theorem diagonalLiftHeight_lipschitz_local
    (M : PlaneHoneycombMatching) (t s : DiagonalPoint) :
    |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤ 15 * periodDistance true t s := by
  have ht := (diagonalSurfacePoint_spec M t).1
  have hs := (diagonalSurfacePoint_spec M s).1
  have hl := steppedSurface_lipschitz (matchingSurface_monotone M) ht hs
  rw [(diagonalSurfacePoint_spec M t).2, (diagonalSurfacePoint_spec M s).2] at hl
  have hcoord : |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| ≤
      ∑ i : Fin 3, |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i| :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 3 => |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hheight : |diagonalLiftHeight M t - diagonalLiftHeight M s| =
      |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| := by
    simp [diagonalLiftHeight]
  rw [hheight]
  exact hcoord.trans hl

theorem diagonalLiftHeight_integrable (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (t : DiagonalPoint) :
    Integrable (fun M : PlaneHoneycombMatching => diagonalLiftHeight M t) μ := by
  have hb (M : PlaneHoneycombMatching) :
      |diagonalLiftHeight M t| ≤ 15 * periodDistance true t (0, 0) := by
    have h := diagonalLiftHeight_lipschitz_local M t (0, 0)
    rw [diagonalLiftHeight_origin, sub_zero] at h
    simpa using h
  apply Integrable.mono' (integrable_const (15 * periodDistance true t (0, 0)))
    (diagonalLiftHeight_measurable t).aestronglyMeasurable
  exact Filter.Eventually.of_forall hb

private theorem meanDiagonalLift_zero (L : StationaryErgodicLozengeLaw) :
    meanDiagonalLift L (0, 0) = 0 := by
  have hfun : (fun M : PlaneHoneycombMatching => diagonalLiftHeight M (0, 0)) = 0 := by
    funext M
    exact diagonalLiftHeight_origin M
  simp [meanDiagonalLift, hfun]

private theorem meanLiftSlope_eq_basisMean (L : StationaryErgodicLozengeLaw) :
    meanLiftSlope L = (meanDiagonalLift L (1, 0), meanDiagonalLift L (0, 1)) := by
  have hfun1 : (fun M : PlaneHoneycombMatching =>
      diagonalLiftHeight M (1, 0) - diagonalLiftHeight M (0, 0)) =
        fun M => diagonalLiftHeight M (1, 0) := by
    funext M
    have h0 : diagonalLiftHeight M (0, 0) = 0 := by
      exact diagonalLiftHeight_origin M
    rw [h0, sub_zero]
  have hfun2 : (fun M : PlaneHoneycombMatching =>
      diagonalLiftHeight M (0, 1) - diagonalLiftHeight M (0, 0)) =
        fun M => diagonalLiftHeight M (0, 1) := by
    funext M
    have h0 : diagonalLiftHeight M (0, 0) = 0 := by
      exact diagonalLiftHeight_origin M
    rw [h0, sub_zero]
  simp [meanLiftSlope, meanDiagonalLift, hfun1, hfun2]

private theorem meanDiagonalLift_add_lattice
    (L : StationaryErgodicLozengeLaw) (t : DiagonalPoint) (k : HexCoord) :
    meanDiagonalLift L (t + diagonalPointOfHexCoord k) =
      meanDiagonalLift L t + meanDiagonalLift L (diagonalPointOfHexCoord k) := by
  letI := L.probability
  let f : PlaneHoneycombMatching → ℝ := fun M => diagonalLiftHeight M t
  have hstat := L.stationary_integral k f (diagonalLiftHeight_integrable L.measure t)
  have hcov : (fun M => diagonalLiftHeight (translatePlaneMatching (-k) M) t) =
      fun M => diagonalLiftHeight M (t + diagonalPointOfHexCoord k) -
        diagonalLiftHeight M (diagonalPointOfHexCoord k) := by
    funext M
    rw [diagonalLiftHeight_translate, diagonalLiftHeight_integer]
  rw [hcov] at hstat
  have hsub : Integrable
      (fun M => diagonalLiftHeight M (t + diagonalPointOfHexCoord k) -
        diagonalLiftHeight M (diagonalPointOfHexCoord k)) L.measure :=
    (diagonalLiftHeight_integrable L.measure _).sub
      (diagonalLiftHeight_integrable L.measure _)
  rw [integral_sub (diagonalLiftHeight_integrable L.measure _)
    (diagonalLiftHeight_integrable L.measure _)] at hstat
  have h0 := meanDiagonalLift_zero L
  simp only [f, meanDiagonalLift] at hstat ⊢
  linarith

private theorem meanDiagonalLift_lattice_add
    (L : StationaryErgodicLozengeLaw) (k l : HexCoord) :
    meanDiagonalLift L (diagonalPointOfHexCoord (k + l)) =
      meanDiagonalLift L (diagonalPointOfHexCoord k) +
        meanDiagonalLift L (diagonalPointOfHexCoord l) := by
  simpa [Prod.mk_add_mk, diagonalPointOfHexCoord] using
    meanDiagonalLift_add_lattice L (diagonalPointOfHexCoord k) l

private theorem meanDiagonalLift_lattice_linear
    (L : StationaryErgodicLozengeLaw) (k : HexCoord) :
    meanDiagonalLift L (diagonalPointOfHexCoord k) =
      (k.1 : ℝ) * meanDiagonalLift L (diagonalPointOfHexCoord (1, 0)) +
        (k.2 : ℝ) * meanDiagonalLift L (diagonalPointOfHexCoord (0, 1)) := by
  have hadd := meanDiagonalLift_lattice_add L
  let g : HexCoord →+ ℝ := {
    toFun := fun q => meanDiagonalLift L (diagonalPointOfHexCoord q)
    map_zero' := by simpa [diagonalPointOfHexCoord] using meanDiagonalLift_zero L
    map_add' := fun a b => hadd a b
  }
  have hk : k = k.1 • (1, 0) + k.2 • (0, 1) := by
    ext <;> simp
  change g k = _
  rw [hk, map_add, map_zsmul, map_zsmul]
  simp [g, diagonalPointOfHexCoord]

private theorem integral_orientation_event
    (L : StationaryErgodicLozengeLaw) (v : HexVertex) (i : Fin 3)
    (hset : MeasurableSet {M : PlaneHoneycombMatching | M.val v = i}) :
    (∫ M, (if M.val v = i then (1 : ℝ) else 0) ∂L.measure) =
      L.measure.real {M : PlaneHoneycombMatching | M.val v = i} := by
  rw [show (fun M : PlaneHoneycombMatching =>
      if M.val v = i then (1 : ℝ) else 0) =
        Set.indicator {M : PlaneHoneycombMatching | M.val v = i}
          (fun _ => (1 : ℝ)) by
      funext M
      by_cases h : M.val v = i <;> simp [h]]
  rw [integral_indicator_const 1 hset]
  simp

private theorem integral_negative_orientation_event
    (L : StationaryErgodicLozengeLaw) (v : HexVertex) (i : Fin 3)
    (hset : MeasurableSet {M : PlaneHoneycombMatching | M.val v = i}) :
    (∫ M, (if M.val v = i then (-1 : ℝ) else 0) ∂L.measure) =
      - L.measure.real {M : PlaneHoneycombMatching | M.val v = i} := by
  have hfun : (fun M : PlaneHoneycombMatching =>
      if M.val v = i then (-1 : ℝ) else 0) =
        fun M => -(if M.val v = i then (1 : ℝ) else 0) := by
    funext M
    split_ifs <;> norm_num
  rw [hfun, integral_neg, integral_orientation_event L v i hset]

private theorem diagonalLiftHeight_lipschitz
    (M : PlaneHoneycombMatching) (t s : DiagonalPoint) :
    |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤
      15 * periodDistance true t s := by
  have ht := (diagonalSurfacePoint_spec M t).1
  have hs := (diagonalSurfacePoint_spec M s).1
  have hl := steppedSurface_lipschitz (matchingSurface_monotone M) ht hs
  rw [(diagonalSurfacePoint_spec M t).2, (diagonalSurfacePoint_spec M s).2] at hl
  have hcoord : |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| ≤
      ∑ i : Fin 3, |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i| :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 3 => |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hheight : |diagonalLiftHeight M t - diagonalLiftHeight M s| =
      |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| := by
    simp [diagonalLiftHeight]
  rw [hheight]
  exact hcoord.trans hl

private theorem diagonalLiftIncrement_shift_covariant
    (M : PlaneHoneycombMatching)
    (t : DiagonalPoint) (k l : HexCoord) :
    diagonalLiftIncrement (translatePlaneMatching (-k) M) t l =
      diagonalLiftIncrement M (t + diagonalPointOfHexCoord k) l := by
  unfold diagonalLiftIncrement
  rw [diagonalLiftHeight_translate M k (t + diagonalPointOfHexCoord l),
    diagonalLiftHeight_translate M k t]
  have harg : t + diagonalPointOfHexCoord l + diagonalPointOfHexCoord k =
      t + diagonalPointOfHexCoord k + diagonalPointOfHexCoord l := by abel
  rw [harg]
  ring_nf

private theorem diagonalLiftIncrement_additive
    (M : PlaneHoneycombMatching)
    (t : DiagonalPoint) (k l : HexCoord) :
    diagonalLiftIncrement M t (k + l) =
      diagonalLiftIncrement M t k +
        diagonalLiftIncrement (translatePlaneMatching (-k) M) t l := by
  rw [diagonalLiftIncrement_shift_covariant M t k l]
  unfold diagonalLiftIncrement
  have harg : diagonalPointOfHexCoord (k + l) =
      diagonalPointOfHexCoord k + diagonalPointOfHexCoord l := by
    ext <;> simp [diagonalPointOfHexCoord, Prod.fst_add, Prod.snd_add]
  rw [harg]
  ring_nf

private theorem white_origin_orientation_density
    (L : StationaryErgodicLozengeLaw) :
    L.measure.real {M : PlaneHoneycombMatching |
      M.val (whiteVertex (0, 0)) = 1} = lozengeOrientationDensity L 1 := by
  let A : Set PlaneHoneycombMatching :=
    {M | M.val (blackVertex (0, 0)) = 1}
  let B : Set PlaneHoneycombMatching :=
    {M | M.val (whiteVertex (0, 0)) = 1}
  have hEq : B = (translatePlaneMatching (1, 0)) ⁻¹' A := by
    ext M
    change M.val (whiteVertex (0, 0)) = 1 ↔
      (translatePlaneMatching (1, 0) M).val (blackVertex (0, 0)) = 1
    have hrec := M.choice_neighbor_iff (whiteVertex (0, 0)) 1
    simpa [translatePlaneMatching, translateHex, lozengeNeighbor,
      honeycombWhiteNeighborCoord, blackVertex, whiteVertex] using hrec.symm
  have hmeasA : MeasurableSet A := by
    simpa [A] using orientation_event_measurable (blackVertex (0, 0)) 1
  have hmeasB : MeasurableSet B := by
    simpa [B] using orientation_event_measurable (whiteVertex (0, 0)) 1
  have hstat : L.measure ((translatePlaneMatching (1, 0)) ⁻¹' A) = L.measure A := by
    simpa using L.stationary_set (-1, 0) A hmeasA
  rw [← hEq] at hstat
  have hreal := congrArg ENNReal.toReal hstat
  change (L.measure B).toReal = (L.measure A).toReal
  exact hreal

/-! ### Statement — `lem:positive-density-proper-lift#mean-slope`

The target declaration is

```lean
theorem positive_density_proper_lift_mean_slope
    (L : StationaryErgodicLozengeLaw) :
    (∀ (M : PlaneHoneycombMatching) (t : DiagonalPoint) (k : HexCoord),
      |diagonalLiftIncrement M t k| ≤
        15 * periodDistance true t (t + diagonalPointOfHexCoord k)) ∧
    (∀ (M : PlaneHoneycombMatching) (t : DiagonalPoint) (k l : HexCoord),
      diagonalLiftIncrement M t (k + l) =
        diagonalLiftIncrement M t k +
          diagonalLiftIncrement (translatePlaneMatching (-k) M) t l) ∧
    (∀ (M : PlaneHoneycombMatching) (t : DiagonalPoint) (k l : HexCoord),
      diagonalLiftIncrement (translatePlaneMatching (-k) M) t l =
        diagonalLiftIncrement M (t + diagonalPointOfHexCoord k) l) ∧
    (∀ t : DiagonalPoint, ∀ k : HexCoord,
      meanDiagonalLift L (t + diagonalPointOfHexCoord k) =
        meanDiagonalLift L t +
          (k.1 : ℝ) * (meanLiftSlope L).1 + (k.2 : ℝ) * (meanLiftSlope L).2) ∧
    (∀ t : DiagonalPoint, ∀ k : HexCoord,
      (meanDiagonalLift L (t + diagonalPointOfHexCoord k) -
          (k.1 : ℝ) * (meanLiftSlope L).1 - (k.2 : ℝ) * (meanLiftSlope L).2) =
        meanDiagonalLift L t) ∧
    meanLiftSlope L =
      (-lozengeOrientationDensity L 0, -lozengeOrientationDensity L 1)
```

- The source hypothesis (a stationary ergodic lozenge law with positive orientation densities) is the binder `L`; its structure fields are a probability law on plane matchings, stationarity, ergodicity, and positive densities. `diagonalLiftHeight_measurable`, `diagonalLiftHeight_integrable`, and `diagonalLiftHeight_translate` separately prove the canonical lift's analytic and covariance properties, so none is assumed as a field.
- Source quantifiers over the lattice steps are `k l : HexCoord`; `t : DiagonalPoint` is the real diagonal-plane coordinate.
- The lift increments form a bounded stationary additive cocycle (in the proof of Lemma 6.5 [`lem:positive-density-proper-lift`], `g` is uniformly Lipschitz and its lattice increments form a stationary centered cocycle); this is the first three conjuncts: the lift geometry gives the uniform Lipschitz bound, the second is the cocycle identity, and the third is stationarity/covariance under a lattice shift.
- `m_i = E(f(e_i)-f(0))`: `meanLiftSlope` is defined by the two expectations of those increments. The normalization follows from `diagonalLiftHeight_integer` and `matchingHeight_zero`.
- `E f(t+k)=E f(t)+m.k`: the fourth conjunct.
- Periodicity of `E f(t) - m.t`: the fifth conjunct gives periodicity under every lattice vector.
- Averaging the three source face gradients with orientation densities: the final equality; integer lift increments are the matching height cochain, and translation invariance identifies the white-anchor probability with its black-anchor density. Each lozenge has unit area, so these anchor frequencies are the source's mean area fractions.

Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/

/-- The bounded stationary additive lift cocycle and its mean slope.
Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
theorem positive_density_proper_lift_mean_slope
    (L : StationaryErgodicLozengeLaw) :
    (∀ (M : PlaneHoneycombMatching) (t : DiagonalPoint) (k : HexCoord),
      |diagonalLiftIncrement M t k| ≤
        15 * periodDistance true t (t + diagonalPointOfHexCoord k)) ∧
    (∀ (M : PlaneHoneycombMatching) (t : DiagonalPoint) (k l : HexCoord),
      diagonalLiftIncrement M t (k + l) =
        diagonalLiftIncrement M t k +
          diagonalLiftIncrement (translatePlaneMatching (-k) M) t l) ∧
    (∀ (M : PlaneHoneycombMatching) (t : DiagonalPoint) (k l : HexCoord),
      diagonalLiftIncrement (translatePlaneMatching (-k) M) t l =
        diagonalLiftIncrement M (t + diagonalPointOfHexCoord k) l) ∧
    (∀ t : DiagonalPoint, ∀ k : HexCoord,
      meanDiagonalLift L (t + diagonalPointOfHexCoord k) =
        meanDiagonalLift L t +
          (k.1 : ℝ) * (meanLiftSlope L).1 + (k.2 : ℝ) * (meanLiftSlope L).2) ∧
    (∀ t : DiagonalPoint, ∀ k : HexCoord,
      (meanDiagonalLift L (t + diagonalPointOfHexCoord k) -
          (k.1 : ℝ) * (meanLiftSlope L).1 - (k.2 : ℝ) * (meanLiftSlope L).2) =
        meanDiagonalLift L t) ∧
    meanLiftSlope L =
      (-lozengeOrientationDensity L 0, -lozengeOrientationDensity L 1) := by
  have hmean1 : (meanLiftSlope L).1 = -lozengeOrientationDensity L 0 := by
    have hfun : (fun M : PlaneHoneycombMatching =>
        diagonalLiftHeight M (1, 0) - diagonalLiftHeight M (0, 0)) =
        fun M => if M.val (blackVertex (0, 0)) = 0 then (-1 : ℝ) else 0 := by
      funext M
      have h1 : diagonalLiftHeight M (1, 0) = (matchingEastStep M (0, 0) : ℝ) := by
        have hInt := diagonalLiftHeight_integer M (1, 0)
        have hInt' : diagonalLiftHeight M (1, 0) = (matchingHeight M (1, 0) : ℝ) := by
          simpa [diagonalPointOfHexCoord] using hInt
        have he := matchingHeight_east M (0, 0)
        have h00 : matchingHeight M (0, 0) = 0 := by
          change matchingHeight M 0 = 0
          exact matchingHeight_zero M
        have he' : matchingHeight M (1, 0) = matchingEastStep M (0, 0) := by
          calc
            matchingHeight M (1, 0) = matchingHeight M (0, 0) + matchingEastStep M (0, 0) := he
            _ = matchingEastStep M (0, 0) := by rw [h00]; ring
        exact hInt'.trans (congrArg (fun z : ℤ => (z : ℝ)) he')
      have h0 : diagonalLiftHeight M (0, 0) = 0 := by
        exact diagonalLiftHeight_origin M
      rw [h1, h0]
      simp [matchingEastStep]
    change (∫ M, diagonalLiftHeight M (1, 0) - diagonalLiftHeight M (0, 0)
      ∂L.measure) = -lozengeOrientationDensity L 0
    rw [hfun]
    have hset := orientation_event_measurable (blackVertex (0, 0)) 0
    have h := integral_negative_orientation_event L (blackVertex (0, 0)) 0 hset
    simpa [lozengeOrientationDensity] using h
  have hmean2 : (meanLiftSlope L).2 = -lozengeOrientationDensity L 1 := by
    have hfun : (fun M : PlaneHoneycombMatching =>
        diagonalLiftHeight M (0, 1) - diagonalLiftHeight M (0, 0)) =
        fun M => if M.val (whiteVertex (0, 0)) = 1 then (-1 : ℝ) else 0 := by
      funext M
      have h1 : diagonalLiftHeight M (0, 1) = (matchingNorthStep M (0, 0) : ℝ) := by
        have hInt := diagonalLiftHeight_integer M (0, 1)
        have hInt' : diagonalLiftHeight M (0, 1) = (matchingHeight M (0, 1) : ℝ) := by
          simpa [diagonalPointOfHexCoord] using hInt
        have hn := matchingHeight_north M (0, 0)
        have h00 : matchingHeight M (0, 0) = 0 := by
          change matchingHeight M 0 = 0
          exact matchingHeight_zero M
        have hn' : matchingHeight M (0, 1) = matchingNorthStep M (0, 0) := by
          calc
            matchingHeight M (0, 1) = matchingHeight M (0, 0) + matchingNorthStep M (0, 0) := hn
            _ = matchingNorthStep M (0, 0) := by rw [h00]; ring
        exact hInt'.trans (congrArg (fun z : ℤ => (z : ℝ)) hn')
      have h0 : diagonalLiftHeight M (0, 0) = 0 := by
        exact diagonalLiftHeight_origin M
      rw [h1, h0]
      simp [matchingNorthStep]
    change (∫ M, diagonalLiftHeight M (0, 1) - diagonalLiftHeight M (0, 0)
      ∂L.measure) = -lozengeOrientationDensity L 1
    rw [hfun]
    have hset := orientation_event_measurable (whiteVertex (0, 0)) 1
    have h := integral_negative_orientation_event L (whiteVertex (0, 0)) 1 hset
    rw [h, white_origin_orientation_density L]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M t k
    simpa [diagonalLiftIncrement, abs_sub_comm] using
      diagonalLiftHeight_lipschitz M t (t + diagonalPointOfHexCoord k)
  · intro M t k l
    exact diagonalLiftIncrement_additive M t k l
  · intro M t k l
    exact diagonalLiftIncrement_shift_covariant M t k l
  · intro t k
    have hsl := meanLiftSlope_eq_basisMean L
    have hsl1 : (meanLiftSlope L).1 = meanDiagonalLift L (diagonalPointOfHexCoord (1, 0)) := by
      simpa [diagonalPointOfHexCoord] using congrArg Prod.fst hsl
    have hsl2 : (meanLiftSlope L).2 = meanDiagonalLift L (diagonalPointOfHexCoord (0, 1)) := by
      simpa [diagonalPointOfHexCoord] using congrArg Prod.snd hsl
    rw [meanDiagonalLift_add_lattice L t k, meanDiagonalLift_lattice_linear L k,
      hsl1, hsl2]
    ring
  · intro t k
    have hmean := meanDiagonalLift_add_lattice L t k
    have hlin := meanDiagonalLift_lattice_linear L k
    have hsl := meanLiftSlope_eq_basisMean L
    have hsl1 : (meanLiftSlope L).1 = meanDiagonalLift L (diagonalPointOfHexCoord (1, 0)) := by
      simpa [diagonalPointOfHexCoord] using congrArg Prod.fst hsl
    have hsl2 : (meanLiftSlope L).2 = meanDiagonalLift L (diagonalPointOfHexCoord (0, 1)) := by
      simpa [diagonalPointOfHexCoord] using congrArg Prod.snd hsl
    rw [hmean, hlin, hsl1, hsl2]
    ring
  · ext
    · exact hmean1
    · exact hmean2

end TiltedIsing.Impl.Transfer

end

