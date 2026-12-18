-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrientation
import Mathlib.Tactic

/-! # Relabelling the slots of an occurrence family inside its three blocks

Step (b4-datum). Two occurrence families that list the same plane slots in the same
words but enumerate each of the black, the white and the retained slots in a different order
differ by a permutation of the three blocks that preserves each block, i.e. by
`blockPerm κb κw κt`. We show that the signed connected Wick sum of the plane covariance, the
only place where the enumeration enters the plane readout, changes only by the retained sign:
`wickSign * planeConnectedWickSum` of the relabelled family is `sign κt` times the original. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- A permutation of the three blocks of occurrence slots preserving each block. -/
@[expose] def blockPerm (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin q ⊕ (Fin q ⊕ Fin t)) :=
  Equiv.sumCongr κb (Equiv.sumCongr κw κt)

@[simp] theorem blockPerm_inl (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    blockPerm κb κw κt (.inl i) = .inl (κb i) := rfl

@[simp] theorem blockPerm_inr_inl (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (i : Fin q) : blockPerm κb κw κt (.inr (.inl i)) = .inr (.inl (κw i)) := rfl

@[simp] theorem blockPerm_inr_inr (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (a : Fin t) : blockPerm κb κw κt (.inr (.inr a)) = .inr (.inr (κt a)) := rfl

theorem sign_blockPerm (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (blockPerm κb κw κt) =
      Equiv.Perm.sign κb * (Equiv.Perm.sign κw * Equiv.Perm.sign κt) := by
  unfold blockPerm
  rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr]

/-- The block-preserving permutation of the slot indices. -/
@[expose] def slotPerm (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin (q + q + t)) :=
  (slotEnum q t).permCongr (blockPerm κb κw κt)

theorem sign_slotPerm (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (slotPerm κb κw κt) =
      Equiv.Perm.sign κb * (Equiv.Perm.sign κw * Equiv.Perm.sign κt) := by
  unfold slotPerm
  rw [Equiv.Perm.sign_permCongr, sign_blockPerm]

theorem slotPerm_slotEnum (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (x : Fin q ⊕ (Fin q ⊕ Fin t)) :
    slotPerm κb κw κt (slotEnum q t x) = slotEnum q t (blockPerm κb κw κt x) := by
  simp [slotPerm, Equiv.permCongr_apply]

theorem slotPerm_black (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    slotPerm κb κw κt (Fin.castAdd t (Fin.castAdd q i)) = Fin.castAdd t (Fin.castAdd q (κb i)) := by
  have := slotPerm_slotEnum κb κw κt (.inl i)
  simpa using this

theorem slotPerm_white (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    slotPerm κb κw κt (Fin.castAdd t (Fin.natAdd q i)) = Fin.castAdd t (Fin.natAdd q (κw i)) := by
  have := slotPerm_slotEnum κb κw κt (.inr (.inl i))
  simpa using this

theorem slotPerm_retained (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (a : Fin t) :
    slotPerm κb κw κt (Fin.natAdd (q + q) a) = Fin.natAdd (q + q) (κt a) := by
  have := slotPerm_slotEnum κb κw κt (.inr (.inr a))
  simpa using this

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The occurrence family with the slots of each block enumerated in a different order. -/
@[expose] noncomputable def relabelledFamily (A : GaussianOccurrenceFamily V (q + q + t))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) : GaussianOccurrenceFamily V (q + q + t) :=
  firstTreeOccurrenceRelabel A (slotPerm κb κw κt)

theorem relabelledFamily_blackVertex (A : GaussianOccurrenceFamily V (q + q + t))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    (relabelledFamily A κb κw κt).blackVertex i = A.blackVertex (κb i) := by
  unfold relabelledFamily GaussianOccurrenceFamily.blackVertex
  change A.owner (slotPerm κb κw κt (Fin.castAdd t (Fin.castAdd q i))) = _
  rw [slotPerm_black]

theorem relabelledFamily_whiteVertex (A : GaussianOccurrenceFamily V (q + q + t))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    (relabelledFamily A κb κw κt).whiteVertex i = A.whiteVertex (κw i) := by
  unfold relabelledFamily GaussianOccurrenceFamily.whiteVertex
  change A.owner (slotPerm κb κw κt (Fin.castAdd t (Fin.natAdd q i))) = _
  rw [slotPerm_white]

theorem relabelledFamily_owner_retained (A : GaussianOccurrenceFamily V (q + q + t))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (a : Fin t) :
    (relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) a) =
      A.owner (Fin.natAdd (q + q) (κt a)) := by
  unfold relabelledFamily
  change A.owner (slotPerm κb κw κt (Fin.natAdd (q + q) a)) = _
  rw [slotPerm_retained]

theorem relabelledFamily_wickSign {s : ℕ} (A : GaussianOccurrenceFamily (Fin s) (q + q + t))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    (relabelledFamily A κb κw κt).wickSign =
      (Equiv.Perm.sign κb : ℂ) * ((Equiv.Perm.sign κw : ℂ) * ((Equiv.Perm.sign κt : ℂ) *
        A.wickSign)) := by
  unfold relabelledFamily
  rw [jetKernelTree_wickSign_relabel, sign_slotPerm]
  simp only [Units.val_mul, Int.cast_mul]
  ring

/-- The enumeration of the slots of the relabelled family. -/
@[expose] def relabelPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i) :=
  (blockPerm κb κw κt).trans pick

@[simp] theorem relabelPick_inl (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    relabelPick pick κb κw κt (.inl i) = pick (.inl (κb i)) := rfl

@[simp] theorem relabelPick_inr_inl (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (i : Fin q) :
    relabelPick pick κb κw κt (.inr (.inl i)) = pick (.inr (.inl (κw i))) := rfl

@[simp] theorem relabelPick_inr_inr (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (a : Fin t) :
    relabelPick pick κb κw κt (.inr (.inr a)) = pick (.inr (.inr (κt a))) := rfl

theorem placedBlack_relabelPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (P : PlacedBlocks f src) :
    placedBlack (relabelPick pick κb κw κt) P = placedBlack pick P ∘ κb := by
  funext i; unfold placedBlack; simp

theorem placedWhite_relabelPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (P : PlacedBlocks f src) :
    placedWhite (relabelPick pick κb κw κt) P = placedWhite pick P ∘ κw := by
  funext i; unfold placedWhite; simp

theorem placedRetained_relabelPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (keepSource : Fin m → Σ i, Fin (src i)) (P : PlacedBlocks f src) :
    placedRetained (relabelPick pick κb κw κt) keepSource P =
      placedRetained pick keepSource P ∘ Sum.map κt id := by
  funext k; cases k with
  | inl a => unfold placedRetained; simp
  | inr l => rfl

/-- The Fourier test of the retained legs transports along the retained relabelling. -/
theorem planeRetainedTest_relabel (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (κt : Equiv.Perm (Fin t)) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (x : (Fin t ⊕ Fin m) → ℝ × ℝ) :
    planeRetainedTest P hs (κ ∘ Sum.map κt id) (x ∘ Sum.map κt id) = planeRetainedTest P hs κ x := by
  unfold planeRetainedTest
  exact Equiv.prod_comp (Equiv.sumCongr κt (Equiv.refl (Fin m)))
    (fun k => Complex.exp (planeLinePairing P hs (κ k) (x k)))

theorem planeBlackDirs_relabelPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) :
    planeBlackDirs (relabelPick pick κb κw κt) dirs = planeBlackDirs pick dirs ∘ κb := by
  funext i; unfold planeBlackDirs; simp

theorem planeWhiteDirs_relabelPick (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) :
    planeWhiteDirs (relabelPick pick κb κw κt) dirs = planeWhiteDirs pick dirs ∘ κw := by
  funext i; unfold planeWhiteDirs; simp

/-- The reindexing of the Wick permutations by the relabelling of the lines. -/
@[expose] def wickRelabel (κb κw : Equiv.Perm (Fin q)) : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin q) :=
  (Equiv.mulLeft κb).trans (Equiv.mulRight κw⁻¹)

theorem wickRelabel_apply (κb κw σ : Equiv.Perm (Fin q)) (i : Fin q) :
    wickRelabel κb κw σ (κw i) = κb (σ i) := by
  simp [wickRelabel, Equiv.Perm.mul_apply]

theorem diracWickContractionGraph_relabel {V : Type*} (b w : Fin q → V)
    (κb κw σ : Equiv.Perm (Fin q)) :
    diracWickContractionGraph (b ∘ κb) (w ∘ κw) σ =
      diracWickContractionGraph b w (wickRelabel κb κw σ) := by
  ext u v
  simp only [diracWickContractionGraph, Function.comp_apply]
  constructor
  · rintro ⟨hne, i, h⟩
    refine ⟨hne, κw i, ?_⟩
    rwa [wickRelabel_apply]
  · rintro ⟨hne, i, h⟩
    refine ⟨hne, κw.symm i, ?_⟩
    have h1 : (wickRelabel κb κw) σ i = κb (σ (κw.symm i)) := by
      have := wickRelabel_apply κb κw σ (κw.symm i)
      rwa [Equiv.apply_symm_apply] at this
    simp only [Equiv.apply_symm_apply]
    rwa [← h1]

theorem planeConnectedWickSum_relabel
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src)
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    planeConnectedWickSum D g j (relabelledFamily A κb κw κt) (relabelPick pick κb κw κt)
        (χ ∘ κb) (ψ ∘ κw) dirs P =
      (Equiv.Perm.sign κb : ℂ) * (Equiv.Perm.sign κw : ℂ) *
        planeConnectedWickSum D g j A pick χ ψ dirs P := by
  unfold planeConnectedWickSum
  conv_rhs => rw [← Equiv.sum_comp (wickRelabel κb κw)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hb : (relabelledFamily A κb κw κt).blackVertex = A.blackVertex ∘ κb :=
    funext (relabelledFamily_blackVertex A κb κw κt)
  have hw : (relabelledFamily A κb κw κt).whiteVertex = A.whiteVertex ∘ κw :=
    funext (relabelledFamily_whiteVertex A κb κw κt)
  rw [hb, hw, diracWickContractionGraph_relabel]
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex
      (wickRelabel κb κw σ)).reachableSetoid = ⊤
  · simp only [hc, ite_true]
    unfold gaussianMomentCoefficient
    have hsign : ((Equiv.Perm.sign (wickRelabel κb κw σ) : ℤˣ) : ℂ) =
        (Equiv.Perm.sign κb : ℂ) * (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign κw : ℂ) := by
      simp [wickRelabel, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    have hprod : ∏ i, nativeSquarePlanarPlacementCovariance D g j χ ψ (placedBlack pick P)
        (placedWhite pick P) (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)
        (wickRelabel κb κw σ i) i =
        ∏ i, nativeSquarePlanarPlacementCovariance D g j (χ ∘ κb) (ψ ∘ κw)
          (placedBlack (relabelPick pick κb κw κt) P) (placedWhite (relabelPick pick κb κw κt) P)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inl i)).1
            ((relabelPick pick κb κw κt) (Sum.inl i)).2)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).1
            ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).2) (σ i) i := by
      rw [← Equiv.prod_comp κw]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [wickRelabel_apply]
      simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, relabelPick_inl,
        relabelPick_inr_inl, placedBlack, placedWhite, Function.comp_apply]
    rw [hprod, hsign]
    have hsq : ((Equiv.Perm.sign κb : ℤˣ) : ℂ) * ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign κb) with h | h <;> simp [h]
    have hsq' : ((Equiv.Perm.sign κw : ℤˣ) : ℂ) * ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign κw) with h | h <;> simp [h]
    generalize ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = a at hsq ⊢
    generalize ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = b at hsq' ⊢
    generalize ((Equiv.Perm.sign σ : ℤˣ) : ℂ) = c
    generalize (∏ i, nativeSquarePlanarPlacementCovariance D g j (χ ∘ κb) (ψ ∘ κw)
          (placedBlack (relabelPick pick κb κw κt) P) (placedWhite (relabelPick pick κb κw κt) P)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inl i)).1
            ((relabelPick pick κb κw κt) (Sum.inl i)).2)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).1
            ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).2) (σ i) i) = x
    linear_combination (-(c * x * b * b)) * hsq + (-(c * x)) * hsq'
  · simp only [hc, ite_false, mul_zero]

/-- Relabelling the slots inside the blocks changes the signed connected Wick sum only by the
retained sign. -/
theorem wickSign_mul_planeConnectedWickSum_relabel
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src)
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    (relabelledFamily A κb κw κt).wickSign * planeConnectedWickSum D g j
        (relabelledFamily A κb κw κt) (relabelPick pick κb κw κt) (χ ∘ κb) (ψ ∘ κw) dirs P =
      (Equiv.Perm.sign κt : ℂ) * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P) := by
  rw [relabelledFamily_wickSign, planeConnectedWickSum_relabel]
  have hsq : ((Equiv.Perm.sign κb : ℤˣ) : ℂ) * ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign κb) with h | h <;> simp [h]
  have hsq' : ((Equiv.Perm.sign κw : ℤˣ) : ℂ) * ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign κw) with h | h <;> simp [h]
  generalize ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = a at hsq ⊢
  generalize ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = b at hsq' ⊢
  generalize ((Equiv.Perm.sign κt : ℤˣ) : ℂ) = c
  generalize planeConnectedWickSum D g j A pick χ ψ dirs P = x
  generalize A.wickSign = w
  linear_combination (c * w * x * b * b) * hsq + (c * w * x) * hsq'

end

end TiltedIsing.Impl.Reference.Packet7R1
