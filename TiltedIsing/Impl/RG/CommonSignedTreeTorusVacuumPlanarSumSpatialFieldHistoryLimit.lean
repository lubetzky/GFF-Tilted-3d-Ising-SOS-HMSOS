-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareTuple
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRowLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPairedSlots
import Mathlib.Tactic

/-! # Both emitted colours in the limit of one original cutoff-one history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

private theorem colour_of_fastRole {N : ℕ} (colour : Fin N → Bool) (E : Finset (Fin N))
    (b : Bool) (i : Fin N)
    (h : firstTreeChoiceRole colour E i = if b then .fastBlack else .fastWhite) :
    colour i = b := by
  classical
  by_cases hi : i ∈ E <;> cases b <;> cases hc : colour i <;>
    simp_all [firstTreeChoiceRole]

private theorem colourScale_product_eq_external {N : ℕ}
    (colour : Fin N → Bool) (s : TorusFirstStepBBFChoice colour) (r : ℂ) (hr : r ≠ 0) :
    let role := firstTreeChoiceRole colour s.val
    let c (b : Bool) := if b then r else r⁻¹
    (∏ j : Fin N, c (colour j)) =
      ∏ j : Fin (firstTreeRoleCount role .external),
        c (colour (firstTreeRoleExternalSlot role s.property j)) := by
  intro role c
  let e := firstTreeBalancedRoleEnum role s.property
  change _ = ∏ j, c (colour (e (Fin.natAdd _ j)))
  have he : (∏ j : Fin N, c (colour j)) = ∏ j, c (colour (e j)) :=
    (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  rw [he, Fin.prod_univ_add, Fin.prod_univ_add]
  have hb (i : Fin (firstTreeRoleCount role .fastBlack)) :
      colour (e (Fin.castAdd _ (Fin.castAdd _ i))) = true :=
    colour_of_fastRole colour s.val true _ (firstTreeRoleBlackSlot_role role s.property i)
  have hw (i : Fin (firstTreeRoleCount role .fastBlack)) :
      colour (e (Fin.castAdd _ (Fin.natAdd _ i))) = false :=
    colour_of_fastRole colour s.val false _ (firstTreeRoleWhiteSlot_role role s.property i)
  simp only [hb,hw,c,ite_true,Bool.false_eq_true,ite_false,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_pow,mul_inv_cancel₀ hr,one_pow,one_mul]

private theorem colourScale_originalProduct {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (r : ℂ) (hr : r ≠ 0) :
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    (∏ i, if !(label i).2 then r else r⁻¹) = 1 := by
  classical
  intro words label
  let N := Fintype.card (FirstTreeInputSlot words)
  let colour i := !(label i).2
  let full := firstTreeChoiceRole colour (Finset.univ : Finset (Fin N))
  obtain ⟨eb,_⟩ := vacuumPlanar_roleFibrePatch P L M (fun _ => false)
    (Finset.univ : Finset (Fin N)) rfl true
  obtain ⟨ew,_⟩ := vacuumPlanar_roleFibrePatch P L M (fun _ => false)
    (Finset.univ : Finset (Fin N)) rfl false
  have h : firstTreeRoleCount full .fastWhite = firstTreeRoleCount full .fastBlack :=
    (Fintype.card_congr eb).trans (Fintype.card_congr ew).symm
  let choice : TorusFirstStepBBFChoice colour := ⟨Finset.univ,h⟩
  have hzero : firstTreeRoleCount full .external = 0 := by
    unfold firstTreeRoleCount
    letI emptyExternal : IsEmpty {i : Fin N // full i = .external} := ⟨by
      intro ⟨i,hi⟩
      simp only [full,firstTreeChoiceRole,Finset.mem_univ,ite_true] at hi
      split at hi <;> contradiction⟩
    exact Fintype.card_eq_zero
  have he := colourScale_product_eq_external colour choice r hr
  letI emptyFullExterior : IsEmpty (Fin (firstTreeRoleCount full .external)) :=
    ⟨fun i => (Fin.cast hzero i).elim0⟩
  exact he.trans (Finset.prod_of_isEmpty _)

/-- Reciprocal normalization cancels on each exterior assignment of
an original history. The cancellation holds before any sum over
histories or output labels. -/
theorem vacuumPlanarWindow_fieldEntry_rescale
    {k n d : ℕ} (P : Fin k → TorusFirstTreesPlanarInput)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (r : ℂ) (hr : r ≠ 0)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (e : HexVertex → GeneratorSpace d) (I : Finset (Fin (2*d)))
    (h : PhysicalFieldBarePlanarHistory P d) :
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let a := firstTreeInputWordFamily words
    let colour i := !(label i).2
    let v (x : HexVertex) := (if x.2 then r⁻¹ else r) • e x
    torusFirstStepBBFCoordinateEntry C a colour (loc ∘ label) (loc ∘ label) (v ∘ label) I h =
    torusFirstStepBBFCoordinateEntry C a colour (loc ∘ label) (loc ∘ label) (e ∘ label) I h := by
  intro words label a colour v
  let role := firstTreeChoiceRole colour h.1.val
  let z := firstTreeRoleExternalSlot role h.1.property
  have hProd : (∏ j : Fin (firstTreeRoleCount role .external),
      if (label (z j)).2 then r⁻¹ else r) = 1 := by
    have he := colourScale_product_eq_external colour h.1 r hr
    have hFull := colourScale_originalProduct P L M r hr
    calc
      _ = ∏ i : Fin (firstTreeRoleCount role .external), if colour (z i) then r else r⁻¹ := by
        apply Finset.prod_congr rfl
        intro i _
        cases hci : (label (z i)).2 <;> simp [colour,hci]
      _ = 1 := he.symm.trans hFull
  unfold torusFirstStepBBFCoordinateEntry torusFirstStepBBFCoordinateSummand
  simp only [Function.comp_apply,v,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [hProd,one_mul]

/-- An individual signed emitted history depends continuously on
the original covariance and every emitted site coefficient. -/
theorem vacuumPlanarWindow_fieldEntry_tendsto
    {ι : Type*} {F : Filter ι} {k n d : ℕ} [Nonempty (Fin k)]
    (P : Fin k → TorusFirstTreesPlanarInput) (loc : HexVertex → Fin n)
    (I : Finset (Fin (2*d))) (h : PhysicalFieldBarePlanarHistory P d)
    (C : ι → Matrix (Fin n) (Fin n) ℂ) (C₀ : Matrix (Fin n) (Fin n) ℂ)
    (e : ι → HexVertex → GeneratorSpace d) (e₀ : HexVertex → GeneratorSpace d)
    (hC : Tendsto C F (𝓝 C₀)) (he : ∀ x, Tendsto (fun t => e t x) F (𝓝 (e₀ x))) :
    let word := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel word
    let a := firstTreeInputWordFamily word
    let colour i := !(label i).2
    Tendsto (fun t => torusFirstStepBBFCoordinateEntry (C t)
      a colour (loc ∘ label) (loc ∘ label) (e t ∘ label) I h) F
      (𝓝 (torusFirstStepBBFCoordinateEntry C₀
        a colour (loc ∘ label) (loc ∘ label) (e₀ ∘ label) I h)) := by
  intro word label a colour
  let role := firstTreeChoiceRole colour h.1.val
  let z := firstTreeRoleExternalSlot role h.1.property
  let H (t : ι) := ∏ j, e t (label (z j)) (h.2.2.2 j)
  let H₀ := ∏ j, e₀ (label (z j)) (h.2.2.2 j)
  have hH : Tendsto H F (𝓝 H₀) :=
    tendsto_finsetProd _ fun j _ => (tendsto_pi_nhds.mp (he (label (z j)))) _
  have hGram := (continuous_bbfCoordinateEntry a colour (loc ∘ label) (loc ∘ label)
    (fun _ => fun _ => 1) I h).continuousAt.tendsto.comp hC
  have hMove (A : Matrix (Fin n) (Fin n) ℂ) (w : HexVertex → GeneratorSpace d) :
      torusFirstStepBBFCoordinateEntry A a colour (loc ∘ label) (loc ∘ label) (w ∘ label) I h =
      torusFirstStepBBFCoordinateEntry A a colour (loc ∘ label) (loc ∘ label) (fun _ => fun _ => 1) I h *
        (∏ j, w (label (z j)) (h.2.2.2 j)) := by
    simp only [torusFirstStepBBFCoordinateEntry,torusFirstStepBBFCoordinateSummand,Function.comp_apply,
      Finset.prod_const_one,mul_one,z]
    ring
  simp_rw [hMove]
  exact hGram.mul hH

/-- For a fixed original planar history and exterior coordinate, the
signed normalized BBF entry converges to the bare cutoff-one row when
the site map preserves the slot positions, the pairings converge to the
native cutoff-one lattice row and the emitted waves converge with the
reciprocal colour rescalings. The rescalings cancel in each exterior
assignment. -/
theorem physicalFieldBarePlanarRow_tendsto_cutoffOne_of_pairing_and_wave
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ] {F : Filter ι}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (w : LiquidHoneycombWeights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {k n : ℕ} (e : Fin 2 → CoefficientRgEdge) (owner : Fin 2 → Fin (k+1))
    (u : VacuumPlanarTuple T e owner) (h : PhysicalFieldBarePlanarHistory u.val.1 G.modes)
    (I : Finset (Fin (2*G.modes))) (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (r : ℂ) (hr : r ≠ 0)
    (C : ι → Matrix (Fin n) (Fin n) ℂ) (v : ι → HexVertex → GeneratorSpace G.modes)
    (hC : Tendsto C F (𝓝 (fun a b =>
      physicalVacuumNativeLatticeRow S.family S.member O 1 (s a-s b))))
    (hv : ∀ x, Tendsto (fun t => v t x) F
      (𝓝 ((if x.2 then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 1 x))) :
    let word := vacuumBarePlanarWords u.val.1
    let label := firstTreeInputSlotLabel word
    (∀ i, s (loc (label i)) = torusFirstStepModeCoordinates (label i).1) →
    let marks := vacuumLiftedSourceEdge T e u.val.2
    let amp i := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 i)
      (sourceAllocatedDirections owner marks i)
    Tendsto (fun t => (2 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i, amp i) *
      torusFirstStepBBFCoordinateEntry (C t) (firstTreeInputWordFamily word)
        (fun i => !(label i).2) (loc ∘ label) (loc ∘ label) (v t ∘ label) I h) F
      (𝓝 (physicalFieldBarePlanarCutoffRow D β ξ w G S O e owner u h 1 I)) := by
  intro word label hs marks amp
  let B : Matrix (Fin n) (Fin n) ℂ := fun a b =>
    physicalVacuumNativeLatticeRow S.family S.member O 1 (s a-s b)
  let W := physicalFieldBarePlanarRetainedWave G S O 1
  let A := (2 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i, amp i)
  let f := firstTreeInputWordFamily word
  let colour i := !(label i).2
  have ht := (vacuumPlanarWindow_fieldEntry_tendsto u.val.1 loc I h C B v _
    hC hv).const_mul A
  have hscale := vacuumPlanarWindow_fieldEntry_rescale u.val.1 L M r hr B loc W I h
  have hB : B.submatrix (loc ∘ label) (loc ∘ label) =
      fun a b => physicalVacuumNativeLatticeRow S.family S.member O 1
        (torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label b).1) := by
    ext a b
    exact congrArg (physicalVacuumNativeLatticeRow S.family S.member O 1) (congrArg₂ Sub.sub (hs a) (hs b))
  have hEq : A * torusFirstStepBBFCoordinateEntry B f colour (loc ∘ label) (loc ∘ label)
      (W ∘ label) I h = physicalFieldBarePlanarCutoffRow D β ξ w G S O e owner u h 1 I := by
    have hsub :
        torusFirstStepBBFCoordinateEntry B f colour (loc ∘ label) (loc ∘ label) (W ∘ label) I h =
        torusFirstStepBBFCoordinateEntry (B.submatrix (loc ∘ label) (loc ∘ label))
          f colour id id (W ∘ label) I h := rfl
    rw [hsub,hB]
    rfl
  rw [hscale,hEq] at ht
  exact ht

end TiltedIsing.Impl.RG.Packet3

