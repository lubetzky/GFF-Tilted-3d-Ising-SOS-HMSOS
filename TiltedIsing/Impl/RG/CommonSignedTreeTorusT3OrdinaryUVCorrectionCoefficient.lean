-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSign
import Mathlib.Tactic

/-! # The tagged coefficient of a binary quartic correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory

/-- The zero-jet, reflected-position lift of one fixed exterior support
coefficient keeps its exact ordering sign, including the absolute-site
Fermi phase. The support function can be the contribution of a single
original primitive and a fixed lower BBF history. -/
theorem physicalT3_planeOuterPrimitive_perm [LinearOrder FieldOccurrence]
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (σ : Equiv.Perm (Fin n)) :
    coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
        n (α ∘ σ) (x ∘ σ) =
      (σ.sign : ℂ) *
        coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p) n α x := by
  have hj : (∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero) ↔
      (∀ i, (α i).2 = JetMultiIndex.zero) :=
    ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  unfold coefficientRgZeroJetRaw
  by_cases h : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · have h' : 2 ≤ n ∧ ∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero := ⟨h.1, hj.mpr h.2⟩
    simp only [if_pos h', if_pos h]
    rw [coefficientRgTorusFirstStepOrderedBulkKernel, coefficientRgTorusFirstStepOrderedBulkKernel]
    let a := Prod.fst ∘ α
    change initialEndpoint_orderedSupport K
        (initialEndpoint_originalTuple a (fun i => -x i) ∘ σ) *
      infraredFermiPhase p (a ∘ σ) (x ∘ σ) =
      (σ.sign : ℂ) * (initialEndpoint_orderedSupport K
        (initialEndpoint_originalTuple a (fun i => -x i)) * infraredFermiPhase p a x)
    have hp : infraredFermiPhase p (a ∘ σ) (x ∘ σ) = infraredFermiPhase p a x :=
      infraredFermiPhase_reindex p a x σ
    rw [initialEndpoint_orderedSupport_reindex, hp, mul_assoc]
  · have h' : ¬ (2 ≤ n ∧ ∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero) :=
      fun H => h ⟨H.1, hj.mp H.2⟩
    simp only [if_neg h, if_neg h', mul_zero]

private theorem binaryChannel
    (a : GaussianOccurrenceFamily (Fin 2) (1 + 1 + 4)) (C : Matrix (Fin 1) (Fin 1) ℂ)
    (S : Finset (ForestPair (Fin 2))) (hS : S ∈ wickSpanningTrees)
    (c : ContractionHistory 1 S.toList.length) :
    renormalizedVertexBBFChannel a C S c = a.wickSign * C 0 0 := by
  have hr : S.toList.length = 1 := by
    simpa using wickSpanningTrees_card hS
  have hOne {r : ℕ} (hr : r = 1) (c' : ContractionHistory 1 r) :
      contractionHistorySign c' = 1 ∧ contractionCovarianceProduct C c' = C 0 0 := by
    subst r
    change Fin 1 × Fin 1 × Unit at c'
    rcases c' with ⟨i, j, u⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim u ()]
    simp [contractionHistorySign, contractionCovarianceProduct]
  obtain ⟨hsign, hc⟩ := hOne hr c
  have hdet (t : S → ℝ) :
      (wickResidualMatrix S a.blackVertex a.whiteVertex C t c).det = 1 := by
    have hdim : 1 - S.toList.length = 0 := by omega
    letI residualEmpty : IsEmpty (Fin (1 - S.toList.length)) := ⟨fun i =>
      (Nat.not_lt_zero i.val) (hdim ▸ i.isLt)⟩
    exact Matrix.det_isEmpty
  simp only [renormalizedVertexBBFChannel, hsign, hc, Units.val_one, Int.cast_one,
    mul_one, hdet, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hvol : volume (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  rw [setIntegral_const]
  simp [measureReal_def, hvol]

/-- The binary degree-four multiplier on the native carrier, for either
placement of the quartic child. The single BBF edge carries the actual
covariance entry. -/
theorem physicalT3_binaryQuarticCorrectionVertexFactor
    {q n : ℕ} (hq : q = 1) (hn : n = 4)
    {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (v : PhysicalT3ProductionVertex a [] S)
    (h : ((a.words 0).length = 4 ∧ (a.words 1).length = 2) ∨
      ((a.words 0).length = 2 ∧ (a.words 1).length = 4)) :
    physicalT3PlaneVertexFactor g v =
      ((v.2.1.sign : ℂ) * a.wickSign) / 96 *
        g (v.2.2.1.val ⟨0, by omega⟩) (v.2.2.1.val ⟨1, by omega⟩) := by
  subst q n
  rw [physicalT3PlaneVertexFactor, binaryChannel _ _ _ v.2.2.2.1.property]
  have hf (i : Fin 2) : (subword ([] : SourceWord) v.1 i).length = 0 := rfl
  have hprod : (∏ i : Fin 2, ((a.words i).length.factorial : ℂ)) = 48 := by
    rw [Fin.prod_univ_two]
    rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> norm_num [h₀, h₁, Nat.factorial]
  simp only [physicalT3CutoffVertexFactor, hf, jetKernelOneStepDatumNormalization,
    hprod, List.length_nil, Nat.factorial_zero, Nat.cast_one,
    mul_one, jetKernelOneStepCovariance, show Fin.castAdd 1 (0 : Fin 1) = 0 from rfl,
    show Fin.natAdd 1 (0 : Fin 1) = 1 from rfl]
  norm_num [Nat.factorial]
  ring

private theorem maskedChild_apply {q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : SourceWord → Raw) (α : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin 2)
    {k : ℕ} (hk : (a.words i).length = k) (Y : Fin k → JetLeg × Pt)
    (hY : physicalT3PlaneChildWord α x v i = Y ∘ Fin.cast hk)
    (hm : mask i (Prod.fst ∘ physicalT3PlaneChildWord α x v i)) :
    sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j)) i
        (Prod.fst ∘ physicalT3PlaneChildWord α x v i)
        (Prod.snd ∘ physicalT3PlaneChildWord α x v i) =
      U [] k (Prod.fst ∘ Y) (Prod.snd ∘ Y) := by
  rw [sourceRGRawMaskedInput, ite_eq_left hm, hY]
  subst k
  rfl

/-- For a binary address with one quartic and one quadratic, the native
masked weight contains the exact mixed coefficient of the two tags. Both
child placements use the same upper test. The primitive term is read from
its original exterior support coefficient. -/
theorem physicalT3_binaryQuarticCorrectionWeight_of_orderedChildren
    [LinearOrder FieldOccurrence] {q n : ℕ} (hq : q = 1) (hn : n = 4)
    {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin 2) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (i₄ i₂ : Fin 2) (hi : i₄ ≠ i₂)
    (h₄ : (a.words i₄).length = 4) (h₂ : (a.words i₂).length = 2)
    (hm : ∀ i, mask i (Prod.fst ∘ physicalT3PlaneChildWord α x v i))
    (P₀ : Fin 4 → JetLeg × Pt) (Q₀ : Fin 2 → JetLeg × Pt)
    (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2))
    (hP : physicalT3PlaneChildWord α x v i₄ = P₀ ∘ σ ∘ Fin.cast h₄)
    (hQ : physicalT3PlaneChildWord α x v i₂ = Q₀ ∘ τ ∘ Fin.cast h₂)
    (hs : (v.2.1.sign : ℂ) * a.wickSign = -((σ.sign : ℂ) * (τ.sign : ℂ)))
    (K : Finset FieldOccurrence → ℂ) {p : Fin 2 → ℝ × ℝ}
    (J : JetKernel p) (test u z : ℂ) :
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let U : SourceWord → Raw := fun _ k b y =>
      (if k = 4 then u * P k b y else 0) + (if k = 2 then z * J.value k b y else 0)
    test * physicalT3ProductionVertexWeight mask g U α x v =
      u * z * (-(g (v.2.2.1.val ⟨0, by omega⟩) (v.2.2.1.val ⟨1, by omega⟩) *
        P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) *
        J.value 2 (Prod.fst ∘ Q₀) (Prod.snd ∘ Q₀) * test) / 96) := by
  intro P U
  let child (i : Fin 2) := sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j)) i
    (Prod.fst ∘ physicalT3PlaneChildWord α x v i)
    (Prod.snd ∘ physicalT3PlaneChildWord α x v i)
  have hlen : ((a.words 0).length = 4 ∧ (a.words 1).length = 2) ∨
      ((a.words 0).length = 2 ∧ (a.words 1).length = 4) := by
    fin_cases i₄ <;> fin_cases i₂
    · exact (hi rfl).elim
    · exact Or.inl ⟨h₄,h₂⟩
    · exact Or.inr ⟨h₂,h₄⟩
    · exact (hi rfl).elim
  have hprod : (∏ i, child i) = child i₄ * child i₂ := by
    rw [Fin.prod_univ_two]
    fin_cases i₄ <;> fin_cases i₂
    · exact (hi rfl).elim
    · rfl
    · exact mul_comm _ _
    · exact (hi rfl).elim
  have hchildP : child i₄ = u * ((σ.sign : ℂ) * P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀)) := by
    dsimp only [child]
    rw [maskedChild_apply v mask U α x i₄ h₄ (P₀ ∘ σ) hP (hm i₄)]
    simp [U]
    rw [← Function.comp_assoc, ← Function.comp_assoc]
    exact Or.inl (physicalT3_planeOuterPrimitive_perm K p 4 (Prod.fst ∘ P₀)
      (Prod.snd ∘ P₀) σ)
  have hchildQ : child i₂ = z * ((τ.sign : ℂ) * J.value 2 (Prod.fst ∘ Q₀) (Prod.snd ∘ Q₀)) := by
    dsimp only [child]
    rw [maskedChild_apply v mask U α x i₂ h₂ (Q₀ ∘ τ) hQ (hm i₂)]
    simp [U]
    rw [← Function.comp_assoc, ← Function.comp_assoc]
    exact Or.inl (J.antisymmetric 2 (Prod.fst ∘ Q₀) (Prod.snd ∘ Q₀) τ)
  have hfactor : physicalT3ProductionVertexWeight mask g U α x v =
      physicalT3PlaneVertexFactor g v * (∏ i, child i) := by
    unfold physicalT3ProductionVertexWeight physicalT3PlaneVertexFactor
      jetKernelOneStepInputProduct
    change _ * (_ * ((∏ i, child i) * _)) = _ * (∏ i, child i)
    ring
  rw [hfactor, hprod, hchildP, hchildQ,
    physicalT3_binaryQuarticCorrectionVertexFactor hq hn g v hlen, hs]
  rcases Int.units_eq_one_or σ.sign with hσ | hσ <;>
    rcases Int.units_eq_one_or τ.sign with hτ | hτ <;>
    simp [hσ, hτ] <;> ring

end TiltedIsing.Impl.RG.Packet3
