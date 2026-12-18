-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftFibersHeight
public import TiltedIsing.Impl.Transfer.LiftSublinearGrowth
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionErgodicity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Tactic

/-!
# Physical anchors on a proper lift

The deterministic anchor map used to relate diagonal translations to physical translations in
`lem:physical-reconstruction#ergodicity`, the proof of Lemma 6.15 [`lem:physical-reconstruction`]. A graph lift
has exactly one orientation-2 horizontal face over each physical base square, and every
orientation-2 diagonal face is obtained this way.
-/

@[expose] public section

open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open MeasureTheory

namespace TiltedIsing.Impl.Transfer

/-- The diagonal anchor of the horizontal face over a physical base square. -/
noncomputable def physicalHorizontalAnchor (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (z : ℤ × ℤ) : HexCoord :=
  (z.1 - TiltedIsing.columnHeight (matchingSurface M) z,
    z.2 - TiltedIsing.columnHeight (matchingSurface M) z)

/-- The anchor map points to the orientation-2 lozenge of the horizontal face. -/
theorem physicalHorizontalAnchor_orientation
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (z : ℤ × ℤ) :
    M.val (blackVertex (physicalHorizontalAnchor M z)) = 2 := by
  obtain ⟨p, hp, hh, hp₁, hp₂⟩ := horizontalFace_diagonalAnchor M hgraph z
  have heq : physicalHorizontalAnchor M z = p := by
    apply Prod.ext <;> simp [physicalHorizontalAnchor, hp₁, hp₂]
  rw [heq]
  exact hp

/-- The matching height at a physical horizontal-face anchor is the surface height minus one. -/
theorem physicalHorizontalAnchor_matchingHeight
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (z : ℤ × ℤ) :
    matchingHeight M (physicalHorizontalAnchor M z) =
      TiltedIsing.columnHeight (matchingSurface M) z - 1 := by
  obtain ⟨p, hp, hh, hp₁, hp₂⟩ := horizontalFace_diagonalAnchor M hgraph z
  have heq : physicalHorizontalAnchor M z = p := by
    apply Prod.ext <;> simp [physicalHorizontalAnchor, hp₁, hp₂]
  rw [heq]
  exact hh

/-- Proper graph lifts give an injective physical-to-diagonal anchor map. -/
theorem physicalHorizontalAnchor_injective
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) :
    Function.Injective (physicalHorizontalAnchor M) := by
  intro z w hzw
  have hz := physicalHorizontalAnchor_matchingHeight M hgraph z
  have hw := physicalHorizontalAnchor_matchingHeight M hgraph w
  rw [hzw] at hz
  have hheight : TiltedIsing.columnHeight (matchingSurface M) z =
      TiltedIsing.columnHeight (matchingSurface M) w := by omega
  rcases z with ⟨z₁, z₂⟩
  rcases w with ⟨w₁, w₂⟩
  simp only [physicalHorizontalAnchor, Prod.mk.injEq] at hzw
  apply Prod.ext <;> omega

/-- Every orientation-2 lozenge is the anchor of a unique physical horizontal face. -/
theorem physicalHorizontalAnchor_surjective
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (p : HexCoord)
    (hp : M.val (blackVertex p) = 2) :
    ∃ z : ℤ × ℤ, physicalHorizontalAnchor M z = p := by
  let H := matchingHeight M p + 1
  let z : ℤ × ℤ := (p.1 + H, p.2 + H)
  have hcube : matchingFaceCube M p = (p.1 + H, p.2 + H, H - 1) := by
    ext <;> simp [matchingFaceCube, matchingCube, H, hp, TiltedIsing.unitVec] <;> omega
  have hface : IsSurfacePlaquette (matchingSurface M)
      (p.1 + H, p.2 + H, H - 1) 2 := by
    simpa [hcube, hp, TiltedIsing.unitVec] using matchingFaceCube_surface M p
  have hbelow : matchingSurface M (z.1, z.2, H - 1) = true := by
    have := hface.1
    simpa [z, TiltedIsing.unitVec] using this
  have habove : matchingSurface M (z.1, z.2, H) = false := by
    have := hface.2
    simpa [z, TiltedIsing.unitVec] using this
  have hlo : H - 1 < TiltedIsing.columnHeight (matchingSurface M) z := by
    rw [hgraph z (H - 1)] at hbelow
    exact decide_eq_true_eq.mp hbelow
  have hhi : ¬ H < TiltedIsing.columnHeight (matchingSurface M) z := by
    rw [hgraph z H] at habove
    exact decide_eq_false_iff_not.mp habove
  have hheight : TiltedIsing.columnHeight (matchingSurface M) z = H := by omega
  refine ⟨z, ?_⟩
  apply Prod.ext <;> simp [physicalHorizontalAnchor, z, hheight, H] <;> omega

/-- The physical anchor map bijects base squares with orientation-2 diagonal anchors. -/
theorem physicalHorizontalAnchor_bijective
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) :
    Function.Bijective (fun z : ℤ × ℤ =>
      (⟨physicalHorizontalAnchor M z,
        physicalHorizontalAnchor_orientation M hgraph z⟩ :
          {p : HexCoord // M.val (blackVertex p) = 2})) := by
  constructor
  · intro z w h
    exact physicalHorizontalAnchor_injective M hgraph (congrArg Subtype.val h)
  · intro p
    obtain ⟨z, hz⟩ := physicalHorizontalAnchor_surjective M hgraph p.val p.property
    exact ⟨z, Subtype.ext hz⟩

/-- The root horizontal face of an orientation-2-rooted matching is over physical square `(1,1)`. -/
theorem physicalHorizontalAnchor_root
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    physicalHorizontalAnchor M (1, 1) = 0 := by
  have hcube : matchingFaceCube M 0 = (1, 1, 0) := by
    simp [matchingFaceCube, matchingCube, hroot, matchingHeight_zero,
      TiltedIsing.unitVec]
  have hface : IsSurfacePlaquette (matchingSurface M) (1, 1, 0) 2 := by
    simpa [hroot, hcube] using matchingFaceCube_surface M 0
  have hbelow : matchingSurface M (1, 1, 0) = true := hface.1
  have habove : matchingSurface M (1, 1, 1) = false := by
    simpa [IsSurfacePlaquette, TiltedIsing.unitVec] using hface.2
  have hlo : 0 < TiltedIsing.columnHeight (matchingSurface M) (1, 1) := by
    rw [hgraph (1, 1) 0] at hbelow
    exact decide_eq_true_eq.mp hbelow
  have hhi : ¬ 1 < TiltedIsing.columnHeight (matchingSurface M) (1, 1) := by
    rw [hgraph (1, 1) 1] at habove
    exact decide_eq_false_iff_not.mp habove
  have hheight : TiltedIsing.columnHeight (matchingSurface M) (1, 1) = 1 := by omega
  simp [physicalHorizontalAnchor, hheight]

/-- Translate a rooted matching to the horizontal face at physical displacement `v` and reroot it
by the canonical lift normalization. -/
noncomputable def physicalRerootMatching
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v : HexCoord) :
    TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  translatePlaneMatching
    (-(physicalHorizontalAnchor M (v + (1, 1)) - physicalHorizontalAnchor M (1, 1))) M

private theorem translatePlaneMatching_origin
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (k : HexCoord) :
    (translatePlaneMatching (-k) M).val (blackVertex 0) = M.val (blackVertex k) := by
  simp [translatePlaneMatching, translateHex, blackVertex]

private theorem matchingHeight_translate_normalized_forPalm
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (k p : HexCoord) :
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

private theorem matchingSurface_translate_normalized_forPalm
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (k : HexCoord)
    (c : ℤ × ℤ × ℤ) :
    matchingSurface (translatePlaneMatching (-k) M) c =
      matchingSurface M (c + (k.1 + matchingHeight M k,
        k.2 + matchingHeight M k, matchingHeight M k)) := by
  have hp : diagProj (c + (k.1 + matchingHeight M k,
      k.2 + matchingHeight M k, matchingHeight M k)) = diagProj c + k := by
    ext <;> simp [diagProj] <;> ring
  simp only [matchingSurface, hp, matchingHeight_translate_normalized_forPalm]
  change decide (c.2.2 ≤ matchingHeight M (diagProj c + k) - matchingHeight M k) =
    decide (c.2.2 + matchingHeight M k ≤ matchingHeight M (diagProj c + k))
  apply Bool.decide_congr
  omega

private theorem physicalRerootMatching_eq_translate
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    physicalRerootMatching M v =
      translatePlaneMatching (-(physicalHorizontalAnchor M (v + (1, 1)))) M := by
  rw [physicalRerootMatching, physicalHorizontalAnchor_root M hgraph hroot]
  simp

/-- The canonical reroot translates the normalized surface by the requested physical vector,
with a common vertical recentering determined by the anchor column. -/
theorem physicalRerootMatching_surface
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (c : ℤ × ℤ × ℤ) :
    matchingSurface (physicalRerootMatching M v) c =
      matchingSurface M (c + (v.1, v.2,
        TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1)) := by
  let a := physicalHorizontalAnchor M (v + (1, 1))
  have hheight : matchingHeight M a =
      TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1 :=
    physicalHorizontalAnchor_matchingHeight M hgraph (v + (1, 1))
  have ha1 : a.1 + matchingHeight M a = v.1 := by
    rw [hheight]
    dsimp [a, physicalHorizontalAnchor]
    omega
  have ha2 : a.2 + matchingHeight M a = v.2 := by
    rw [hheight]
    dsimp [a, physicalHorizontalAnchor]
    omega
  rw [physicalRerootMatching_eq_translate M v hgraph hroot]
  rw [matchingSurface_translate_normalized_forPalm]
  change matchingSurface M
    (c + (a.1 + matchingHeight M a, a.2 + matchingHeight M a,
      matchingHeight M a)) =
    matchingSurface M (c + (v.1, v.2,
      TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1))
  rw [ha1, ha2, hheight]

theorem physicalRerootMatching_columnHeight
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v z : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    TiltedIsing.columnHeight (matchingSurface (physicalRerootMatching M v)) z =
      TiltedIsing.columnHeight (matchingSurface M) (z + v) -
        (TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1) := by
  let H := TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1
  have hfiber : fiber 2 (matchingSurface (physicalRerootMatching M v))
      (z.1, z.2, 0) = fun q => decide
        (q < TiltedIsing.columnHeight (matchingSurface M) (z + v) - H) := by
    funext q
    change matchingSurface (physicalRerootMatching M v)
      (setCubeCoord (z.1, z.2, 0) 2 q) = _
    simp only [setCubeCoord]
    change matchingSurface (physicalRerootMatching M v) (z.1, z.2, q) = _
    rw [physicalRerootMatching_surface M v hgraph hroot (z.1, z.2, q)]
    change matchingSurface M (z.1 + v.1, z.2 + v.2, q + H) = _
    have hg := hgraph (z + v) (q + H)
    change matchingSurface M (z.1 + v.1, z.2 + v.2, q + H) = _ at hg
    rw [hg]
    apply Bool.decide_congr
    dsimp [H]
    omega
  rw [← charge_column_eq_columnHeight, hfiber, charge_graphColumn]

theorem physicalRerootMatching_graph
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    IsGraphConfiguration (matchingSurface (physicalRerootMatching M v)) := by
  intro z q
  rw [physicalRerootMatching_surface M v hgraph hroot (z.1, z.2, q)]
  change matchingSurface M
      (z.1 + v.1, z.2 + v.2,
        q + (TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1)) = _
  have hg := hgraph (z + v) (q +
    (TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1))
  change matchingSurface M
      (z.1 + v.1, z.2 + v.2,
        q + (TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1)) = _ at hg
  rw [hg, physicalRerootMatching_columnHeight M v z hgraph hroot]
  apply Bool.decide_congr
  omega

theorem physicalRerootMatching_root
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    (physicalRerootMatching M v).val (blackVertex 0) = 2 := by
  rw [physicalRerootMatching_eq_translate M v hgraph hroot]
  rw [translatePlaneMatching_origin]
  exact physicalHorizontalAnchor_orientation M hgraph (v + (1, 1))

theorem physicalHorizontalAnchor_reroot
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v w : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    physicalHorizontalAnchor (physicalRerootMatching M v) (w + (1, 1)) =
      physicalHorizontalAnchor M (w + v + (1, 1)) -
        physicalHorizontalAnchor M (v + (1, 1)) := by
  have hgraph' := physicalRerootMatching_graph M v hgraph hroot
  have hroot' := physicalRerootMatching_root M v hgraph hroot
  have hcol := physicalRerootMatching_columnHeight M v (w + (1, 1)) hgraph hroot
  simp only [physicalHorizontalAnchor]
  rw [hcol]
  ext <;> simp <;> ring

private theorem translatePlaneMatching_add_forPalm
    (a b : HexCoord) (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    translatePlaneMatching a (translatePlaneMatching b M) =
      translatePlaneMatching (a + b) M := by
  apply Subtype.ext
  funext v
  change M.val (translateHex (-b) (translateHex (-a) v)) =
    M.val (translateHex (-(a + b)) v)
  have hcoord : translateHex (-b) (translateHex (-a) v) =
      translateHex (-(a + b)) v := by
    ext <;> simp [translateHex] <;> ring
  rw [hcoord]

theorem physicalRerootMatching_add
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (v w : HexCoord)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    physicalRerootMatching (physicalRerootMatching M v) w =
      physicalRerootMatching M (v + w) := by
  have hgraphV := physicalRerootMatching_graph M v hgraph hroot
  have hrootV := physicalRerootMatching_root M v hgraph hroot
  rw [physicalRerootMatching_eq_translate
      (physicalRerootMatching M v) w hgraphV hrootV]
  rw [physicalRerootMatching_eq_translate M (v + w) hgraph hroot]
  rw [physicalHorizontalAnchor_reroot M v w hgraph hroot]
  rw [physicalRerootMatching_eq_translate M v hgraph hroot]
  rw [translatePlaneMatching_add_forPalm]
  have hcomm : w + v + (1, 1) = v + w + (1, 1) := by ext <;> simp [add_comm]
  have hshift :
      -(physicalHorizontalAnchor M (w + v + (1, 1)) -
        physicalHorizontalAnchor M (v + (1, 1))) +
        -physicalHorizontalAnchor M (v + (1, 1)) =
          -physicalHorizontalAnchor M (v + w + (1, 1)) := by
    ext <;> simp [hcomm] <;> ring
  rw [hshift]

private theorem translatePlaneMatching_zero
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    translatePlaneMatching (0, 0) M = M := by
  apply Subtype.ext
  funext v
  change M.val (translateHex (-(0, 0)) v) = M.val v
  have hn : (-(0, 0) : HexCoord) = (0, 0) := by ext <;> simp
  rw [hn]
  rcases v with ⟨⟨x, y⟩, b⟩
  simp [translateHex]

theorem physicalRerootMatching_zero
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    physicalRerootMatching M (0, 0) = M := by
  rw [physicalRerootMatching_eq_translate M (0, 0) hgraph hroot]
  have hanchor : physicalHorizontalAnchor M ((0, 0) + (1, 1)) = 0 := by
    simpa using physicalHorizontalAnchor_root M hgraph hroot
  rw [hanchor]
  change translatePlaneMatching (0, 0) M = M
  exact translatePlaneMatching_zero M

/-- The proper lift identifies the diagonal translation orbit on the root section with the
physical translation-and-common-reroot orbit. -/
theorem physicalHorizontalAnchor_orbit_iff
    (M N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraphM : IsGraphConfiguration (matchingSurface M))
    (hrootM : M.val (blackVertex 0) = 2)
    (hrootN : N.val (blackVertex 0) = 2) :
    (∃ k : HexCoord, translatePlaneMatching (-k) M = N) ↔
      ∃ v : HexCoord, physicalRerootMatching M v = N := by
  constructor
  · rintro ⟨k, hk⟩
    have heval := congrArg (fun Q : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      Q.val (blackVertex 0)) hk
    rw [translatePlaneMatching_origin] at heval
    have hMk : M.val (blackVertex k) = 2 := by rw [heval, hrootN]
    obtain ⟨z, hz⟩ := physicalHorizontalAnchor_surjective M hgraphM k hMk
    have hrootAnchor := physicalHorizontalAnchor_root M hgraphM hrootM
    refine ⟨z - (1, 1), ?_⟩
    have hcoord : z - (1, 1) + (1, 1) = z := by ext <;> simp
    change translatePlaneMatching
      (-(physicalHorizontalAnchor M (z - (1, 1) + (1, 1)) -
        physicalHorizontalAnchor M (1, 1))) M = N
    rw [hcoord, hz, hrootAnchor]
    simpa using hk
  · rintro ⟨v, hv⟩
    refine ⟨physicalHorizontalAnchor M (v + (1, 1)) -
      physicalHorizontalAnchor M (1, 1), ?_⟩
    simpa [physicalRerootMatching] using hv

private theorem measurable_matchingEastStep_forPalm (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingEastStep M p) := by
  unfold matchingEastStep
  exact (measurable_of_countable
      (fun i : Fin 3 => if i = 0 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (blackVertex p)).comp measurable_subtype_coe)

private theorem measurable_matchingNorthStep_forPalm (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingNorthStep M p) := by
  unfold matchingNorthStep
  exact (measurable_of_countable
      (fun i : Fin 3 => if i = 1 then (-1 : ℤ) else 0)).comp
    ((measurable_pi_apply (whiteVertex p)).comp measurable_subtype_coe)

private theorem measurable_integerIntegral_forPalm
    (f : ℤ → TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → ℤ)
    (hf : ∀ z, Measurable (f z)) (z : ℤ) :
    Measurable (fun M => integerIntegral (fun q => f q M) z) := by
  induction z using Int.induction_on with
  | zero => simpa using
      (measurable_const : Measurable
        (fun _ : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching => (0 : ℤ)))
  | succ z ih =>
      have hrec : (fun M => integerIntegral (fun q => f q M) (z + 1)) =
          fun M => integerIntegral (fun q => f q M) z + f z M := by
        funext M
        exact integerIntegral_step (fun q => f q M) z
      rw [hrec]
      exact ih.add (hf z)
  | pred z ih =>
      have hrec :
          (fun M => integerIntegral (fun q => f q M) (-(z : ℤ) - 1)) =
            fun M => integerIntegral (fun q => f q M) (-(z : ℤ)) -
              f (-(z : ℤ) - 1) M := by
        funext M
        have hh := integerIntegral_step (fun q => f q M) (-(z : ℤ) - 1)
        have hidx : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
        rw [hidx] at hh
        omega
      rw [hrec]
      exact ih.sub (hf (-(z : ℤ) - 1))

private theorem measurable_matchingHeight_forPalm (p : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingHeight M p) := by
  unfold matchingHeight
  exact (measurable_integerIntegral_forPalm
      (fun y M => matchingNorthStep M (0, y))
      (fun y => measurable_matchingNorthStep_forPalm (0, y)) p.2).add
    (measurable_integerIntegral_forPalm
      (fun x M => matchingEastStep M (x, p.2))
      (fun x => measurable_matchingEastStep_forPalm (x, p.2)) p.1)

private theorem measurable_matchingSurfaceAt_forPalm (c : ℤ × ℤ × ℤ) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      matchingSurface M c) := by
  unfold matchingSurface
  exact (measurable_of_countable (fun h : ℤ => decide (c.2.2 ≤ h))).comp
    (measurable_matchingHeight_forPalm (diagProj c))

private theorem matchingSurface_antitoneIn_forPalm
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (i : Fin 3) :
    AntitoneIn i (matchingSurface M) := by
  intro c
  have hmono := matchingSurface_monotone M
  by_cases htop : matchingSurface M (stepCube c i) = true
  · have hdown := hmono (stepCube c i) i (by simpa using htop)
    have hcoord : stepCube c i - TiltedIsing.unitVec i = c := by
      rcases c with ⟨x, y, z⟩
      fin_cases i <;>
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec,
          Prod.mk_sub_mk]
    rw [hcoord] at hdown
    simp [htop, hdown]
  · cases hval : matchingSurface M (stepCube c i) with
    | false => simp
    | true => exact False.elim (htop hval)

private theorem measurable_hasEnds_fiber_forPalm
    (c : ℤ × ℤ × ℤ) : MeasurableSet
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        HasEnds (fiber 2 (matchingSurface M) c)} := by
  have hleft :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        ∃ L : ℤ, ∀ z < L, fiber 2 (matchingSurface M) c z = true} =
      ⋃ L : ℤ, {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        ∀ z < L, fiber 2 (matchingSurface M) c z = true} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  have hright :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        ∃ R : ℤ, ∀ z ≥ R, fiber 2 (matchingSurface M) c z = false} =
      ⋃ R : ℤ, {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        ∀ z ≥ R, fiber 2 (matchingSurface M) c z = false} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  change MeasurableSet
    ({M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        ∃ L : ℤ, ∀ z < L, fiber 2 (matchingSurface M) c z = true} ∩
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        ∃ R : ℤ, ∀ z ≥ R, fiber 2 (matchingSurface M) c z = false})
  apply MeasurableSet.inter
  · rw [hleft]
    apply MeasurableSet.iUnion
    intro L
    have hlt :
        {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
          ∀ z < L, fiber 2 (matchingSurface M) c z = true} =
        ⋂ z : {z : ℤ // z < L},
          {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
            fiber 2 (matchingSurface M) c z.val = true} := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
    rw [hlt]
    apply MeasurableSet.iInter
    intro z
    change MeasurableSet
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        matchingSurface M (setCubeCoord c 2 z.val) = true}
    exact (measurableSet_singleton true).preimage
      (measurable_matchingSurfaceAt_forPalm (setCubeCoord c 2 z.val))
  · rw [hright]
    apply MeasurableSet.iUnion
    intro R
    have hge :
        {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
          ∀ z ≥ R, fiber 2 (matchingSurface M) c z = false} =
        ⋂ z : {z : ℤ // z ≥ R},
          {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
            fiber 2 (matchingSurface M) c z.val = false} := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
    rw [hge]
    apply MeasurableSet.iInter
    intro z
    change MeasurableSet
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        matchingSurface M (setCubeCoord c 2 z.val) = false}
    exact (measurableSet_singleton false).preimage
      (measurable_matchingSurfaceAt_forPalm (setCubeCoord c 2 z.val))

/-- For a matching surface, proper graph form is equivalent to both vertical tails being
occupied/vacant on every column. The vertical fibers are already antitone by the matching
constraints; the end condition makes the transition finite. -/
theorem matchingSurface_graph_iff_vertical_ends
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) :
    IsGraphConfiguration (matchingSurface M) ↔
      HasFiberEnds 2 (matchingSurface M) := by
  constructor
  · intro hgraph c
    refine ⟨⟨TiltedIsing.columnHeight (matchingSurface M) (c.1, c.2.1), ?_⟩,
      ⟨TiltedIsing.columnHeight (matchingSurface M) (c.1, c.2.1), ?_⟩⟩
    · intro z hz
      change matchingSurface M (c.1, c.2.1, z) = true
      rw [hgraph (c.1, c.2.1) z]
      simp [hz]
    · intro z hz
      change matchingSurface M (c.1, c.2.1, z) = false
      rw [hgraph (c.1, c.2.1) z]
      simp [not_lt.mpr hz]
  · intro hends x z
    let ω := fiber 2 (matchingSurface M) (x.1, x.2, 0)
    have hω : HasEnds ω := hends (x.1, x.2, 0)
    have hanti : Antitone ω := by
      apply antitone_int_of_succ_le
      intro q
      have h := matchingSurface_antitoneIn_forPalm M 2 (x.1, x.2, q)
      simpa [ω, fiber, setCubeCoord, AntitoneIn, stepCube, cubeCoord] using h
    have hsort : ω = sorted ω :=
      sorted_unique ω hω ω hω hanti rfl
    have hcharge : charge ω = TiltedIsing.columnHeight (matchingSurface M) x := by
      simpa [ω] using charge_column_eq_columnHeight (matchingSurface M) x
    have htransition := congrFun hsort z
    change matchingSurface M (x.1, x.2, z) = decide (z < charge ω) at htransition
    rw [hcharge] at htransition
    simpa [ω, fiber, setCubeCoord] using htransition

private theorem measurable_graphConfiguration_forPalm :
    MeasurableSet {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      IsGraphConfiguration (matchingSurface M)} := by
  have hset : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      IsGraphConfiguration (matchingSurface M)} =
      {M | HasFiberEnds 2 (matchingSurface M)} := by
    ext M
    exact (matchingSurface_graph_iff_vertical_ends M)
  rw [hset]
  have hendsSet : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      HasFiberEnds 2 (matchingSurface M)} =
      ⋂ c : ℤ × ℤ × ℤ,
        {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
          HasEnds (fiber 2 (matchingSurface M) c)} := by
    ext M
    simp [HasFiberEnds]
  rw [hendsSet]
  exact MeasurableSet.iInter fun c => measurable_hasEnds_fiber_forPalm c

/-- The canonical Palm carrier consists of proper graph lifts rooted at the orientation-2
horizontal face at the origin. -/
def physicalPalmSection : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  {M | IsGraphConfiguration (matchingSurface M) ∧ M.val (blackVertex 0) = 2}

theorem physicalPalmSection_measurable : MeasurableSet physicalPalmSection := by
  change MeasurableSet
    ({M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        IsGraphConfiguration (matchingSurface M)} ∩
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
        M.val (blackVertex 0) = 2})
  exact measurable_graphConfiguration_forPalm.inter
    ((measurableSet_singleton 2).preimage
      ((measurable_pi_apply (blackVertex 0)).comp measurable_subtype_coe))

theorem physicalPalmSection_reroot_stable :
    ∀ M, M ∈ physicalPalmSection → ∀ v, physicalRerootMatching M v ∈ physicalPalmSection := by
  intro M hM v
  exact ⟨physicalRerootMatching_graph M v hM.1 hM.2,
    physicalRerootMatching_root M v hM.1 hM.2⟩

/-- Route B properness identifies the rooted graph section with the orientation-2 root event
almost surely. Thus the canonical section carries exactly the source Palm mass. -/
theorem physicalPalmSection_eq_rootEvent_ae
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching | M ∈ physicalPalmSection} =ᵐ[L.measure]
      {M | M.val (blackVertex 0) = 2} := by
  filter_upwards [positive_density_proper_lift_fibers_height L hB] with M hproper
  change (IsGraphConfiguration (matchingSurface M) ∧ M.val (blackVertex 0) = 2) =
    (M.val (blackVertex 0) = 2)
  apply propext
  constructor
  · exact And.right
  · intro hroot
    exact ⟨hproper.2.2.1, hroot⟩

theorem physicalPalmSection_measure_eq_orientationDensity
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    L.measure.real physicalPalmSection = lozengeOrientationDensity L 2 := by
  change L.measure.real {M | M ∈ physicalPalmSection} =
    lozengeOrientationDensity L 2
  rw [MeasureTheory.measureReal_congr (physicalPalmSection_eq_rootEvent_ae L hB)]
  rfl

theorem physicalPalmSection_measure_pos
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    0 < L.measure.real physicalPalmSection := by
  rw [physicalPalmSection_measure_eq_orientationDensity L hB]
  exact L.density_positive 2

/-- The column-height map is measurable on any graph-configuration section. The transition at
level `h` is read from the surface values immediately below and above it. -/
theorem measurable_columnHeight_on_graph_section
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (z : ℤ × ℤ) :
    Measurable (fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
      TiltedIsing.columnHeight (matchingSurface x.val) z) := by
  apply measurable_to_countable'
  intro h
  have hlevel :
      {x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} |
          TiltedIsing.columnHeight (matchingSurface x.val) z = h} =
        {x | matchingSurface x.val (z.1, z.2, h - 1) = true} ∩
          {x | matchingSurface x.val (z.1, z.2, h) = false} := by
    ext x
    have hg := hgraph x.val x.property
    change ∀ b z', matchingSurface x.val (b.1, b.2, z') =
      decide (z' < TiltedIsing.columnHeight (matchingSurface x.val) b) at hg
    change (TiltedIsing.columnHeight (matchingSurface x.val) z = h) ↔ _
    change (TiltedIsing.columnHeight (matchingSurface x.val) z = h) ↔
      (matchingSurface x.val (z.1, z.2, h - 1) = true ∧
        matchingSurface x.val (z.1, z.2, h) = false)
    have hbelow := hg z (h - 1)
    have habove := hg z h
    rw [hbelow, habove]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  change MeasurableSet
    {x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} |
      TiltedIsing.columnHeight (matchingSurface x.val) z = h}
  rw [hlevel]
  exact ((measurableSet_singleton true).preimage
      ((measurable_matchingSurfaceAt_forPalm (z.1, z.2, h - 1)).comp
        measurable_subtype_coe)).inter
    ((measurableSet_singleton false).preimage
      ((measurable_matchingSurfaceAt_forPalm (z.1, z.2, h)).comp
        measurable_subtype_coe))

/-- The physical anchor is measurable on a graph section. -/
theorem measurable_physicalHorizontalAnchor_on_graph_section
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (z : ℤ × ℤ) :
    Measurable (fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
      physicalHorizontalAnchor x.val z) := by
  have hcol := measurable_columnHeight_on_graph_section S hgraph z
  unfold physicalHorizontalAnchor
  exact ((measurable_const.sub hcol).prodMk (measurable_const.sub hcol))

private theorem measurable_translatePlaneMatching_forPalm (k : HexCoord) :
    Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      translatePlaneMatching k M) := by
  have hpi : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      fun v : HexVertex => M.val (translateHex (-k) v)) :=
    measurable_pi_iff.mpr fun v =>
      (measurable_pi_apply (translateHex (-k) v)).comp measurable_subtype_coe
  unfold translatePlaneMatching
  exact hpi.subtype_mk

theorem measurable_translatePlaneMatching_joint :
    Measurable (fun p : HexCoord × TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      translatePlaneMatching p.1 p.2) := by
  unfold translatePlaneMatching
  have hpi : Measurable (fun p : HexCoord ×
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
        fun v : HexVertex => p.2.val (translateHex (-p.1) v)) := by
    apply measurable_pi_iff.mpr
    intro v
    exact measurable_from_prod_countable_right fun k =>
      (measurable_pi_apply (translateHex (-k) v)).comp measurable_subtype_coe
  exact hpi.subtype_mk

theorem measurable_physicalRerootMatching_on_graph_section
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (v : HexCoord) :
    Measurable (fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
      physicalRerootMatching x.val v) := by
  have ha := measurable_physicalHorizontalAnchor_on_graph_section S hgraph
    (v + (1, 1))
  have hr := measurable_physicalHorizontalAnchor_on_graph_section S hgraph (1, 1)
  have hk : Measurable (fun x :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
      -(physicalHorizontalAnchor x.val (v + (1, 1)) -
        physicalHorizontalAnchor x.val (1, 1))) := (ha.sub hr).neg
  have hpair : Measurable (fun x :
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} =>
      (-(physicalHorizontalAnchor x.val (v + (1, 1)) -
        physicalHorizontalAnchor x.val (1, 1)), x.val)) :=
    hk.prodMk measurable_subtype_coe
  exact measurable_translatePlaneMatching_joint.comp hpair

/-- The canonical Palm reroot equivalence. Its underlying map is the matching translation to the
unique orientation-2 horizontal face at physical displacement `v`; the inverse uses `-v`. The
carrier-stability premise is a closure property, while the map, inverse, and group laws are built
and proved here. -/
noncomputable def physicalPalmRerootEquiv
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (hroot : ∀ M, M ∈ S → M.val (blackVertex 0) = 2)
    (hstable : ∀ M, M ∈ S → ∀ v, physicalRerootMatching M v ∈ S)
    (v : HexCoord) : MeasurableEquiv
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S}
      {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S} where
  toFun x := ⟨physicalRerootMatching x.val v, hstable x.val x.property v⟩
  invFun x := ⟨physicalRerootMatching x.val (-v), hstable x.val x.property (-v)⟩
  left_inv x := by
    apply Subtype.ext
    calc
      physicalRerootMatching (physicalRerootMatching x.val v) (-v) =
          physicalRerootMatching x.val (v + -v) :=
            physicalRerootMatching_add x.val v (-v)
              (hgraph x.val x.property) (hroot x.val x.property)
      _ = physicalRerootMatching x.val (0, 0) := by congr 1 <;> ext <;> simp
      _ = x.val := physicalRerootMatching_zero x.val
        (hgraph x.val x.property) (hroot x.val x.property)
  right_inv x := by
    apply Subtype.ext
    calc
      physicalRerootMatching (physicalRerootMatching x.val (-v)) v =
          physicalRerootMatching x.val (-v + v) :=
            physicalRerootMatching_add x.val (-v) v
              (hgraph x.val x.property) (hroot x.val x.property)
      _ = physicalRerootMatching x.val (0, 0) := by congr 1 <;> ext <;> simp
      _ = x.val := physicalRerootMatching_zero x.val
        (hgraph x.val x.property) (hroot x.val x.property)
  measurable_toFun :=
    (measurable_physicalRerootMatching_on_graph_section S hgraph v).subtype_mk
  measurable_invFun :=
    (measurable_physicalRerootMatching_on_graph_section S hgraph (-v)).subtype_mk

theorem physicalPalmRerootEquiv_zero
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (hroot : ∀ M, M ∈ S → M.val (blackVertex 0) = 2)
    (hstable : ∀ M, M ∈ S → ∀ v, physicalRerootMatching M v ∈ S) :
    physicalPalmRerootEquiv S hgraph hroot hstable (0, 0) =
      MeasurableEquiv.refl _ := by
  apply MeasurableEquiv.ext
  funext x
  apply Subtype.ext
  exact physicalRerootMatching_zero x.val (hgraph x.val x.property)
    (hroot x.val x.property)

theorem physicalPalmRerootEquiv_add
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (hroot : ∀ M, M ∈ S → M.val (blackVertex 0) = 2)
    (hstable : ∀ M, M ∈ S → ∀ v, physicalRerootMatching M v ∈ S)
    (v w : HexCoord) :
    physicalPalmRerootEquiv S hgraph hroot hstable (v + w) =
      (physicalPalmRerootEquiv S hgraph hroot hstable w).trans
        (physicalPalmRerootEquiv S hgraph hroot hstable v) := by
  apply MeasurableEquiv.ext
  funext x
  apply Subtype.ext
  simpa [physicalPalmRerootEquiv, MeasurableEquiv.trans_apply, add_comm] using
      (physicalRerootMatching_add x.val w v (hgraph x.val x.property)
        (hroot x.val x.property)).symm

@[simp] theorem physicalPalmRerootEquiv_apply_val
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (hroot : ∀ M, M ∈ S → M.val (blackVertex 0) = 2)
    (hstable : ∀ M, M ∈ S → ∀ v, physicalRerootMatching M v ∈ S)
    (v : HexCoord)
    (x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ S}) :
    (physicalPalmRerootEquiv S hgraph hroot hstable v x).val =
      physicalRerootMatching x.val v := rfl

/-- The canonical physical translation action on the rooted proper-lift section. The action is
constructed from the unique horizontal-face anchors and the common lift normalization. -/
noncomputable def physicalPalmRerootAction (v : HexCoord) : MeasurableEquiv
    {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ physicalPalmSection}
    {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ physicalPalmSection} :=
  physicalPalmRerootEquiv physicalPalmSection
    (fun M hM => hM.1) (fun M hM => hM.2)
    (fun M hM w => physicalPalmSection_reroot_stable M hM w) v

theorem physicalPalmRerootAction_zero :
    physicalPalmRerootAction (0, 0) = MeasurableEquiv.refl _ := by
  exact physicalPalmRerootEquiv_zero physicalPalmSection
    (fun M hM => hM.1) (fun M hM => hM.2)
    (fun M hM w => physicalPalmSection_reroot_stable M hM w)

theorem physicalPalmRerootAction_add (v w : HexCoord) :
    physicalPalmRerootAction (v + w) =
      (physicalPalmRerootAction w).trans (physicalPalmRerootAction v) := by
  exact physicalPalmRerootEquiv_add physicalPalmSection
    (fun M hM => hM.1) (fun M hM => hM.2)
    (fun M hM w => physicalPalmSection_reroot_stable M hM w) v w

@[simp] theorem physicalPalmRerootAction_apply_val (v : HexCoord)
    (x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
      M ∈ physicalPalmSection}) :
    (physicalPalmRerootAction v x).val = physicalRerootMatching x.val v := rfl

/-- The source Palm-section ergodicity statement with the reroot action generated internally by
the proper-lift face anchors. No physical action is supplied as extra data. -/
theorem physical_reconstruction_palm_ergodicity
    {μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching}
    [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching μ)
    (hAtranslation : ∀ k M, A.shift k M = translatePlaneMatching (-k) M)
    (E : Set {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
      M ∈ physicalPalmSection})
    (hE : MeasurableSet E)
    (hEinv : ∀ v,
      (physicalPalmRerootAction v ⁻¹' E) =ᵐ[μ.comap (↑)] E) :
    μ.comap (↑) E = 0 ∨ μ.comap (↑) Eᶜ = 0 := by
  refine physical_reconstruction_palm_section_ergodic A physicalPalmSection
    physicalPalmSection_measurable physicalPalmRerootAction
    physicalPalmRerootAction_zero physicalPalmRerootAction_add E hE hEinv ?_
  intro x y
  have horbit := physicalHorizontalAnchor_orbit_iff x.val y.val
    x.property.1 x.property.2 y.property.2
  constructor
  · intro hxy
    obtain ⟨k, hk⟩ := hxy
    obtain ⟨v, hv⟩ := horbit.mp ⟨k, (hAtranslation k x.val).symm.trans hk⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact (physicalPalmRerootAction_apply_val v x).trans hv
  · rintro ⟨v, hxy⟩
    have hphys : physicalRerootMatching x.val v = y.val :=
      (physicalPalmRerootAction_apply_val v x).symm.trans (congrArg Subtype.val hxy)
    obtain ⟨k, hk⟩ := horbit.mpr ⟨v, hphys⟩
    exact ⟨k, (hAtranslation k x.val).trans hk⟩

/-! ### Statement — `lem:physical-reconstruction#ergodicity`

Lean statement, verbatim:

```lean
theorem physical_reconstruction_palm_ergodicity
    {μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching}
    [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching μ)
    (hAtranslation : ∀ k M, A.shift k M = translatePlaneMatching (-k) M)
    (E : Set {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching //
      M ∈ physicalPalmSection})
    (hE : MeasurableSet E)
    (hEinv : ∀ v,
      (physicalPalmRerootAction v ⁻¹' E) =ᵐ[μ.comap (↑)] E) :
    μ.comap (↑) E = 0 ∨ μ.comap (↑) Eᶜ = 0
```

- The stationary ergodic diagonal matching law and its translation action: `A`; `hAtranslation`
  identifies that action with actual plane translations.
- The Palm carrier is the measurable section of proper graph lifts rooted at orientation 2:
  `physicalPalmSection` and `physicalPalmSection_measurable`.
- The reroot action is constructed from the unique face anchors as `physicalPalmRerootAction`;
  measurability, inverse, identity, composition, and section closure follow from the proved
  anchor geometry.
- The measurable physical event and its invariance modulo Palm null sets: `E`, `hE`, and `hEinv`.
- The event is null or conull for the Palm restriction of the diagonal law: the conclusion.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

/-- The proper-lift anchor equivalence supplies the orbit hypothesis in Palm-section
ergodicity. The action laws and event invariance are exactly the source stationarity premises for
physical translations followed by common rerooting. -/
theorem physical_reconstruction_palm_ergodicity_of_anchor_action
    {μ : Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching}
    [IsProbabilityMeasure μ]
    (A : TiltedIsing.Impl.ErgodicCorrectionFieldAction
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching μ)
    (hAtranslation : ∀ k M, A.shift k M = translatePlaneMatching (-k) M)
    (S : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hS : MeasurableSet S)
    (hgraph : ∀ M, M ∈ S → IsGraphConfiguration (matchingSurface M))
    (hroot : ∀ M, M ∈ S → M.val (blackVertex 0) = 2)
    (hstable : ∀ M, M ∈ S → ∀ v, physicalRerootMatching M v ∈ S)
    (E : Set {x : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // x ∈ S})
    (hE : MeasurableSet E)
    (hEinv : ∀ v,
      (physicalPalmRerootEquiv S hgraph hroot hstable v ⁻¹' E) =ᵐ[μ.comap (↑)] E) :
    μ.comap (↑) E = 0 ∨ μ.comap (↑) Eᶜ = 0 := by
  let P : ℤ × ℤ → MeasurableEquiv
      {x : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // x ∈ S}
      {x : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // x ∈ S} :=
    fun v => physicalPalmRerootEquiv S hgraph hroot hstable v
  have hPzero : P (0, 0) = MeasurableEquiv.refl _ :=
    physicalPalmRerootEquiv_zero S hgraph hroot hstable
  have hPadd : ∀ v w, P (v + w) = (P w).trans (P v) := by
    intro v w
    exact physicalPalmRerootEquiv_add S hgraph hroot hstable v w
  apply physical_reconstruction_palm_section_ergodic A S hS P hPzero hPadd E hE hEinv
  intro x y
  have horbit := physicalHorizontalAnchor_orbit_iff x.val y.val
    (hgraph x.val x.property) (hroot x.val x.property) (hroot y.val y.property)
  constructor
  · intro hxy
    obtain ⟨k, hk⟩ := hxy
    obtain ⟨v, hv⟩ := horbit.mp ⟨k, (hAtranslation k x.val).symm.trans hk⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact (physicalPalmRerootEquiv_apply_val S hgraph hroot hstable v x).trans hv
  · rintro ⟨v, hxy⟩
    have hphys : physicalRerootMatching x.val v = y.val :=
      (physicalPalmRerootEquiv_apply_val S hgraph hroot hstable v x).symm.trans
        (congrArg Subtype.val hxy)
    obtain ⟨k, hk⟩ := horbit.mpr ⟨v, hphys⟩
    exact ⟨k, (hAtranslation k x.val).trans hk⟩

/-! The generic supplied-section helper is an implementation lemma. Its user-facing source node
is `physical_reconstruction_palm_ergodicity` above, which constructs and proves the canonical
physical reroot action internally. -/

/-! ### Statement continued

`physicalRerootMatching` subtracts the root face's diagonal anchor, so it is the common-lift
reroot for physical displacement `v`; `physicalHorizontalAnchor_root` identifies that anchor with
zero under the source Palm condition `A₃(o)`. -/

/-! ### HELPER Statement — physical and diagonal orbits agree

Lean statement, verbatim:

```lean
theorem physicalHorizontalAnchor_orbit_iff
    (M N : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraphM : IsGraphConfiguration (matchingSurface M))
    (hrootM : M.val (blackVertex 0) = 2)
    (hrootN : N.val (blackVertex 0) = 2) :
    (∃ k : HexCoord, translatePlaneMatching (-k) M = N) ↔
      ∃ v : HexCoord, physicalRerootMatching M v = N
```

- Rooted proper lift at the source: `M`, `hgraphM`, and `hrootM`.
- Rooted target matching: `N` and `hrootN`.
- Diagonal translation orbit: the left side.
- Physical translation followed by common lift rerooting: `physicalRerootMatching` on the right.
- Orbit equivalence: the biconditional, using the bijection between physical horizontal faces and
  orientation-2 diagonal anchors.

This is the geometric proper-lift bridge needed in `lem:physical-reconstruction#ergodicity`,
the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

end TiltedIsing.Impl.Transfer

end
