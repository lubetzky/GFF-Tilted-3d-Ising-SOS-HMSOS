-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedBulkTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # Exhaust the original plane roots and relative source images jointly -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

private theorem imageRows_hasSum_of_summable
    {Γ R : Type*} [Zero Γ] (row : Γ → R → ℂ) (read : Γ → ℂ)
    (habs : Summable (fun z : Γ × R => ‖row z.1 z.2‖))
    (hread : ∀ γ, HasSum (row γ) (read γ)) :
    Summable (fun γ => ‖read γ‖) ∧
      HasSum (fun z : Γ × R => row z.1 z.2) (∑' γ, read γ) ∧
      (∑' γ, read γ) = read 0 + ∑' γ : {γ : Γ // γ ≠ 0}, read γ.val := by
  have hmass := (summable_prod_of_nonneg (f := fun z : Γ × R => ‖row z.1 z.2‖)
    (fun _ => norm_nonneg _)).mp habs
  have hreadNorm : Summable (fun γ => ‖read γ‖) :=
    hmass.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => by
      rw [← (hread γ).tsum_eq]
      exact norm_tsum_le_tsum_norm (hmass.1 γ)
  refine ⟨hreadNorm, habs.of_norm.hasSum_iff.mpr ?_, ?_⟩
  · rw [habs.of_norm.tsum_prod]
    exact tsum_congr fun γ => (hread γ).tsum_eq
  · rw [hreadNorm.of_norm.tsum_eq_add_tsum_ite 0]
    congr 1
    let S : Set Γ := {γ | γ ≠ 0}
    symm
    refine (tsum_subtype S read).trans ?_
    apply tsum_congr
    intro γ
    by_cases hγ : γ = 0 <;> simp [S, Set.indicator, hγ]

/-- The analytic exhaustion of the scalar plane expansion uses the joint
absolute mass on its literal connected roots and source images. The
window's principal image recovers the unchanged ordered source word. -/
theorem physicalT3PlaneScalarImages_hasSum_of_summable
    (D : KernelChart) (u : (k : ℕ) → KernelState D k)
    (initial : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (k : ℕ) (T : RGTorusShape) {m : ℕ} (w : Fin (m + 1) → CoefficientRgEdge) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let R := Σ s : ℕ, SourceRGVacuumColorDatum (s + 1)
    let U := D.sourceInput (u k) (D.sourcePrefix u initial l k) (l k)
    let g := D.pair (u k).1
    let word (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let row (γ : Γ) (a : R) := connectedScalarRoot g U (word γ) a
    let read (γ : Γ) := connectedScalar g U (word γ)
    Summable (fun z : Γ × R => ‖row z.1 z.2‖) →
    Summable (fun γ => ‖read γ‖) ∧
      HasSum (fun z : Γ × R => row z.1 z.2) (∑' γ, read γ) ∧
      (∑' γ, read γ) = connectedScalar g U (List.ofFn w) +
        ∑' γ : {γ : Γ // γ ≠ 0}, read γ.val := by
  intro Γ R U g word row read habs
  have hFibre := (summable_prod_of_nonneg (f := fun z : Γ × R => ‖row z.1 z.2‖)
    (fun _ => norm_nonneg _)).mp habs
  have hRead (γ : Γ) : HasSum (row γ) (read γ) :=
    connectedScalarRoot_hasSum_of_summable g U (word γ) (hFibre.1 γ)
  have h := imageRows_hasSum_of_summable row read habs hRead
  have hZero : read 0 = connectedScalar g U (List.ofFn w) := by
    simp only [read, word, vacuumLiftedSourceEdge_zero]
  exact ⟨h.1, h.2.1, h.2.2.trans (congrArg (· + _) hZero)⟩

/-- The same joint exhaustion for a field coefficient uses the original
carry and contracted roots of `orderedField` on the prepared prefix. -/
theorem physicalT3PlaneFieldImages_hasSum_of_summable
    (D : KernelChart) (u : (k : ℕ) → KernelState D k)
    (initial : PosWord → Raw) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (k : ℕ) (T : RGTorusShape) {m : ℕ} (w : Fin (m + 1) → CoefficientRgEdge)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let U := D.sourceInput (u k) (D.sourcePrefix u initial l k) (l k)
    let g := D.pair (u k).1
    let word (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T w γ)
    let row (γ : Γ) (a : OrderedFieldRoot) := orderedFieldRoot g U (word γ) a n α x
    let read (γ : Γ) := orderedField g U (word γ) n α x
    Summable (fun z : Γ × OrderedFieldRoot => ‖row z.1 z.2‖) →
    Summable (fun γ => ‖read γ‖) ∧
      HasSum (fun z : Γ × OrderedFieldRoot => row z.1 z.2) (∑' γ, read γ) ∧
      (∑' γ, read γ) = orderedField g U (List.ofFn w) n α x +
        ∑' γ : {γ : Γ // γ ≠ 0}, read γ.val := by
  intro Γ U g word row read habs
  have hFibre := (summable_prod_of_nonneg (f := fun z : Γ × OrderedFieldRoot => ‖row z.1 z.2‖)
    (fun _ => norm_nonneg _)).mp habs
  have hRead (γ : Γ) : HasSum (row γ) (read γ) :=
    (hFibre.1 γ).of_norm.hasSum_iff.mpr
      (orderedField_eq_tsum_roots_of_summable g U (word γ) n α x (hFibre.1 γ)).symm
  have h := imageRows_hasSum_of_summable row read habs hRead
  have hZero : read 0 = orderedField g U (List.ofFn w) n α x := by
    simp only [read, word, vacuumLiftedSourceEdge_zero]
  exact ⟨h.1, h.2.1, h.2.2.trans (congrArg (· + _) hZero)⟩

end TiltedIsing.Impl.RG.Packet3

