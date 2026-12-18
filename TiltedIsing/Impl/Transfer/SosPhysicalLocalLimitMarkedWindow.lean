-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierNode
public import TiltedIsing.Impl.Sos.RestrictedHistoryKernel

/-! # Decoding the actual periodic SOS marks

§6.4 [`sec:sos-physical-limit`]. The common reference face selects the enlarged component
that records all changes of both stages on the requested physical column.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}

/-- Read the two flip flags in the complete marks whose enlarged pattern
contains the horizontally rooted tile of the requested column. -/
def sosPeriodicMarkedColumnFlags
    (L : Finset (SosLocalHistoryComponent n Θ₁ Θ₂))
    (q : PeriodicTile n Θ₁ Θ₂) (c : Cube) : Bool × Bool :=
  (decide (∃ m ∈ L, q ∈ m.pattern ∧ ∃ d ∈ m.outer, d.2 c = true),
   decide (∃ m ∈ L, q ∈ m.pattern ∧ ∃ d ∈ m.inner, d.2 c = true))

private theorem patched_ne_iff {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F) (c : Cube) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c ≠ τ c ↔
      ∃ d ∈ F, d.configuration c ≠ τ c :=
  ⟨patch_changed_spin_member F hF c, fun ⟨d, hd, hc⟩ =>
    patch_changed_spin_of_member F hF d hd c hc⟩

/-- The actual list of complete periodic marks recovers both spin changes
on any column whose reference tile is observed, including wrapping components. -/
theorem sosPeriodicMarkedColumnFlags_eq
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hA : (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)).1 ∈ A)
    (k : ℤ) :
    sosPeriodicMarkedColumnFlags (sosLocalHistoryList B A h)
        (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)) (z.1,z.2,k) =
      (decide (h.intermediate (z.1,z.2,k) ≠ φ.1 (z.1,z.2,k)),
       decide (h.finalSurface (z.1,z.2,k) ≠ h.intermediate (z.1,z.2,k))) := by
  let q := sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)
  let c : Cube := (z.1,z.2,k)
  have hgraph : IsGraphConfiguration φ.1 := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec φ.2) 2) hφ.2.2
  have hgraphS : IsGraphConfiguration h.finalSurface := graphConfiguration_of_verticalAntitone _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.finalPeriodic) 2) h.finalSos
  have select (d : HistoryDefect h) (hd : historyDefectChangesColumn h z d) :
      ∃ C : (sosEnlargedOverlapGraph B h).ConnectedComponent,
        sosLocalHistoryComponent B h C ∈ sosLocalHistoryList B A h ∧
        q ∈ (sosLocalHistoryComponent B h C).pattern ∧
        sosReconstructionComponent B h d = C := by
    have hchange : sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
        sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0 := by
      cases d with
      | inl a =>
        obtain ⟨j, hj⟩ := hd
        apply Or.inl
        apply (sosPhysicalDisplacement_ne_zero_iff _ _ h.intermediateHmsos.1 hgraph z).mpr
        refine ⟨j, ?_⟩
        rw [h.intermediateIsPatch]
        exact patch_changed_spin_of_member _ _ a.val a.property _ hj
      | inr a =>
        obtain ⟨j, hj⟩ := hd
        apply Or.inr
        apply (sosPhysicalDisplacement_ne_zero_iff _ _ hgraphS h.intermediateHmsos.1 z).mpr
        refine ⟨j, ?_⟩
        rw [h.finalIsPatch]
        exact patch_changed_spin_of_member _ _ a.val a.property _ hj
    obtain ⟨_, _, C, _, hq, hC⟩ := sosColumnCarrier_periodic B h z hchange
    have hq' : q ∈ sosReconstructionPattern B h C := by
      simpa only [sosReconstructionPattern, Set.Finite.mem_toFinset] using hq
    refine ⟨C, ?_, hq', (hC d hd).2⟩
    apply Finset.mem_image.mpr
    refine ⟨C, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Finset.not_disjoint_iff.mpr ⟨q.1, hA,
      Finset.mem_biUnion.mpr ⟨q, hq', Finset.mem_insert_self _ _⟩⟩
  unfold sosPeriodicMarkedColumnFlags
  apply Prod.ext
  · apply Bool.decide_congr
    change (∃ m ∈ sosLocalHistoryList B A h, q ∈ m.pattern ∧
      ∃ d ∈ m.outer, d.2 c = true) ↔ h.intermediate c ≠ φ.1 c
    rw [h.intermediateIsPatch, patched_ne_iff]
    constructor
    · rintro ⟨m, hm, _, d, hd, hf⟩
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨o.val, o.property, of_decide_eq_true hf⟩
    · rintro ⟨d, hd, hf⟩
      let o : {d // d ∈ h.outerDefects} := ⟨d, hd⟩
      obtain ⟨C, hmem, hq, hC⟩ := select (.inl o) ⟨k, hf⟩
      exact ⟨_, hmem, hq, _, Finset.mem_image.mpr ⟨o,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hC⟩, rfl⟩, decide_eq_true hf⟩
  · apply Bool.decide_congr
    change (∃ m ∈ sosLocalHistoryList B A h, q ∈ m.pattern ∧
      ∃ d ∈ m.inner, d.2 c = true) ↔ h.finalSurface c ≠ h.intermediate c
    rw [h.finalIsPatch, patched_ne_iff]
    constructor
    · rintro ⟨m, hm, _, d, hd, hf⟩
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨o.val, o.property, of_decide_eq_true hf⟩
    · rintro ⟨d, hd, hf⟩
      let o : {d // d ∈ h.innerDefects} := ⟨d, hd⟩
      obtain ⟨C, hmem, hq, hC⟩ := select (.inr o) ⟨k, hf⟩
      exact ⟨_, hmem, hq, _, Finset.mem_image.mpr ⟨o,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hC⟩, rfl⟩, decide_eq_true hf⟩

/-- Reconstruct the three heights at one base square from its reference
height and the complete marked periodic window, in physical triple order. -/
def sosPeriodicMarkedColumnHeights
    (L : Finset (SosLocalHistoryComponent n Θ₁ Θ₂))
    (q : PeriodicTile n Θ₁ Θ₂) (z : Square) (referenceHeight : ℤ) : ℤ × ℤ × ℤ :=
  let ref (k : ℤ) := decide (k < referenceHeight)
  let flags (k : ℤ) := sosPeriodicMarkedColumnFlags L q (z.1,z.2,k)
  let intermediate (k : ℤ) := if (flags k).1 then !(ref k) else ref k
  let final (k : ℤ) := if (flags k).2 then !(intermediate k) else intermediate k
  (charge final, charge intermediate, referenceHeight)

/-- On each complete marked window containing the reference triangle,
the decoder gives the actual finite-volume heights of both stages. -/
theorem sosPeriodicMarkedColumnHeights_eq
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hA : (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)).1 ∈ A) :
    sosPeriodicMarkedColumnHeights (sosLocalHistoryList B A h)
        (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)) z
        (TiltedIsing.columnHeight φ.1 z) =
      (TiltedIsing.columnHeight h.finalSurface z, TiltedIsing.columnHeight h.intermediate z,
        TiltedIsing.columnHeight φ.1 z) := by
  let q := sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)
  let f := sosPeriodicMarkedColumnFlags (sosLocalHistoryList B A h) q
  let c (k : ℤ) : Cube := (z.1,z.2,k)
  let g (k : ℤ) := decide (k < TiltedIsing.columnHeight φ.1 z)
  let H (k : ℤ) := if (f (c k)).1 then !(g k) else g k
  let S (k : ℤ) := if (f (c k)).2 then !(H k) else H k
  have hgraph : IsGraphConfiguration φ.1 := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec φ.2) 2) hφ.2.2
  have h₁ (k : ℤ) : H k = h.intermediate (c k) := by
    have hf := congrArg Prod.fst (sosPeriodicMarkedColumnFlags_eq B h z A hA k)
    change (f (c k)).1 = decide (h.intermediate (c k) ≠ φ.1 (c k)) at hf
    have hg : g k = φ.1 (c k) := (hgraph z k).symm
    dsimp only [H]
    rw [hf, hg]
    cases h.intermediate (c k) <;> cases φ.1 (c k) <;> decide
  have h₂ (k : ℤ) : S k = h.finalSurface (c k) := by
    have hf := congrArg Prod.snd (sosPeriodicMarkedColumnFlags_eq B h z A hA k)
    change (f (c k)).2 = decide (h.finalSurface (c k) ≠ h.intermediate (c k)) at hf
    dsimp only [S]
    rw [hf, h₁]
    cases h.finalSurface (c k) <;> cases h.intermediate (c k) <;> decide
  change (charge S, charge H, _) = _
  have eH : H = column h.intermediate z := funext h₁
  have eS : S = column h.finalSurface z := funext h₂
  rw [eS, eH]
  exact Prod.ext (charge_column_eq_columnHeight _ _)
    (Prod.ext (charge_column_eq_columnHeight _ _) rfl)

end
end TiltedIsing.Impl.Transfer
end
