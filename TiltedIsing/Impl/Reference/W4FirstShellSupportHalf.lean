-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.Reference.PlaneTrimLabel
import Mathlib.Tactic

/-! # The reciprocal-momentum half of the first-shell signed sums

At a retained coordinate with nonconserved signed torus momentum the plane rows vanish, so the
signed-sum identity reduces to the vanishing of the symbol of the kernel at nonzero reciprocal
physical momentum, which is the exact momentum support of the kernel. -/

public section

open Filter MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3

theorem chartInv_finsum_smul (P : GMT20Parameters) {N : ℕ} (a : Fin N → ℝ)
    (x : Fin N → ℝ × ℝ) :
    P.chartInv (∑ k, a k • x k) = ∑ k, a k • P.chartInv (x k) := by
  ext
  · simp only [GMT20Parameters.chartInv, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.snd_sum,
      Prod.smul_snd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp only [GMT20Parameters.chartInv, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.snd_sum,
      Prod.smul_snd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The chart inverse of the signed lattice momentum of a retained mode tuple is `-(c/2)` times the
signed torus momentum. -/
theorem retained_chartInv_signedMomentum (G : AdaptedInfraredCutoffData) (L : ℝ) {N : ℕ}
    (n : Fin N → ℤ × ℤ) (w : Fin N → ℤˣ) (p : Fin N → Bool) :
    (packet7C3Parameters G).chartInv (∑ k, jetLabelSign (packet7C3SeedJetLabel G (w k) (p k)) •
        (packet7C3Parameters G).modeMomentum L (n k)) =
      -(packet7InitialRadius G / 2) • ∑ k, packet7C3RetainedPhaseSign (!(p k)) •
        referenceDensityShellMomentum (packet7InitialRadius G / 2 * L) (n k) := by
  have hs : packet7InitialRadius G / 2 ≠ 0 := (planeHalf_pos G).ne'
  have hc : packet7InitialRadius G ≠ 0 := fun h => hs (by rw [h]; simp)
  rw [chartInv_finsum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hj : jetLabelSign (packet7C3SeedJetLabel G (w k) (p k)) =
      -packet7C3RetainedPhaseSign (!(p k)) := by
    cases p k <;> simp [packet7C3SeedJetLabel, packet7C3RetainedPhaseSign, jetLabelSign,
      jetBlackLabel, jetWhiteLabel]
  rw [(packet7C3Parameters G).chartInv_modeMomentum L (n k), hj, smul_smul]
  by_cases hL : L = 0
  · subst hL
    ext <;> simp [adaptedMode, referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate]
  ext
  · simp only [adaptedMode, referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, Prod.smul_fst, smul_eq_mul]
    field_simp
  · simp only [adaptedMode, referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, Prod.smul_snd, smul_eq_mul]
    field_simp

/-- The signed torus momentum of a retained mode tuple vanishes exactly when the signed lattice
momentum vanishes. -/
theorem retained_signedMomentum_zero_iff (G : AdaptedInfraredCutoffData) (L : ℝ) {N : ℕ}
    (n : Fin N → ℤ × ℤ) (w : Fin N → ℤˣ) (p : Fin N → Bool) :
    (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
        referenceDensityShellMomentum (packet7InitialRadius G / 2 * L) (n k)) = 0 ↔
      (∑ k, jetLabelSign (packet7C3SeedJetLabel G (w k) (p k)) •
        (packet7C3Parameters G).modeMomentum L (n k)) = 0 := by
  have hs : packet7InitialRadius G / 2 ≠ 0 := (planeHalf_pos G).ne'
  have h := retained_chartInv_signedMomentum G L n w p
  constructor
  · intro hz
    rw [hz, smul_zero] at h
    have := congrArg (packet7C3Parameters G).chart h
    rwa [(packet7C3Parameters G).chart_chartInv,
      show (packet7C3Parameters G).chart (0 : ℝ × ℝ) = 0 by
        simp [GMT20Parameters.chart]] at this
  · intro hz
    rw [hz] at h
    have h0 : (packet7C3Parameters G).chartInv (0 : ℝ × ℝ) = 0 := by
      simp [GMT20Parameters.chartInv]
    rw [h0] at h
    have := h.symm
    rcases smul_eq_zero.mp this with h1 | h1
    · exact absurd (neg_eq_zero.mp h1) hs
    · exact h1

/-- The signed physical momentum of a word is its Fermi part plus the signed quasi-momentum. -/
theorem infraredPhysicalMomenta_sum_eq (p : Fin 2 → ℝ × ℝ) {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) :
    ∑ k, infraredPhysicalMomenta p α q k =
      jetWordMomentum p (fun k => (α k, JetMultiIndex.zero)) +
        ∑ k, jetLabelSign (α k) • q k := by
  unfold jetWordMomentum infraredPhysicalMomenta
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold infraredSignedMomentum jetLabelSign
  split_ifs <;> simp [add_comm]

/-- A kernel supported on flavour-neutral words has vanishing symbol at non-neutral labels. -/
theorem symbol_eq_zero_of_not_flavorNeutral {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (hK : K.ReferenceFlavorNeutral) {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ) (h : ∑ k, referenceFlavorCharge (α k) ≠ 0) :
    K.symbol n α q = 0 := by
  unfold JetKernel.symbol
  refine Finset.sum_eq_zero fun m _ => ?_
  have hv : ∀ x : RGAnchoredPositionTuple n,
      K.value (n + 1) (fun i => (α i, m i)) x.val = 0 := fun x => hK _ _ _ h
  simp [hv]

/-- The support half: a flavour-neutral kernel with exact momentum support has vanishing symbol at
nonconserved signed quasi-momentum and reciprocal physical momentum. -/
theorem symbol_eq_zero_of_nonconserved {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (R : ℝ)
    (hFlav : K.ReferenceFlavorNeutral) (hSupp : K.ExactMomentumSupport R)
    {n : ℕ} (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ k, momentumNorm (q k) ≤ R)
    (hrec : InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k))
    (hS : (∑ k, jetLabelSign (α k) • q k) ≠ 0) : K.symbol n α q = 0 := by
  by_contra hne
  by_cases hn : ∑ k, referenceFlavorCharge (α k) = 0
  · have h0 := hSupp n α q ⟨hq, hrec⟩ hne
    rw [infraredPhysicalMomenta_sum_eq,
      referenceWordMomentum_eq_zero_of_flavorNeutral p (fun k => (α k, JetMultiIndex.zero)) hn,
      zero_add] at h0
    exact hS h0
  · exact hne (symbol_eq_zero_of_not_flavorNeutral K hFlav α q hn)

/-- For a flavour-neutral label word, the physical momentum is the signed quasi-momentum. -/
theorem infraredPhysicalMomenta_sum_of_neutral (p : Fin 2 → ℝ × ℝ) {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (hn : ∑ k, referenceFlavorCharge (α k) = 0) :
    ∑ k, infraredPhysicalMomenta p α q k = ∑ k, jetLabelSign (α k) • q k := by
  rw [infraredPhysicalMomenta_sum_eq,
    referenceWordMomentum_eq_zero_of_flavorNeutral p (fun k => (α k, JetMultiIndex.zero)) hn,
    zero_add]

/-- A plane label term at a non-neutral label word vanishes when the block is flavour neutral or
zero. -/
theorem planeLabelTerm_eq_zero_of_not_neutral (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ) (N : ℕ) (l : I)
    (hl : PlaneFlavourNeutral D (col l) ∨ U l = 0) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hβ : ∑ k, referenceFlavorCharge (β k) ≠ 0) :
    planeLabelTerm D deg col dirs U N l β p = 0 := by
  classical
  rcases hl with hn | hz
  · unfold planeLabelTerm
    split_ifs with h
    · refine Finset.sum_eq_zero fun π _ => ?_
      unfold planeColourLeaf
      rw [if_neg, mul_zero]
      intro hc
      apply hβ
      have h1 : ∀ x, β (π (Fin.cast h x)) = labelOfColour D (col l x) := fun x => by
        rw [← hc x, labelOfColour_planeColourOfLabel]
      have h2 : ∑ x : Fin (deg l), referenceFlavorCharge (β (π (Fin.cast h x))) = 0 := by
        simp only [h1]
        exact hn
      rw [← h2]
      exact (Equiv.sum_comp ((finCongr h).trans π) (fun k => referenceFlavorCharge (β k))).symm
    · rfl
  · exact planeLabelTerm_of_zero D deg col dirs U N l hz β p

/-- Every retained mode of the receiving mask of depth one has quasi-momentum of norm at most `R`. -/
@[expose] def FirstShellRetainedMomentaBound (G : AdaptedInfraredCutoffData) (R : ℝ) : Prop :=
  let c := packet7InitialRadius G
  ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L 1 Z) =
        (basis _).coord u Z) →
      ∀ k, momentumNorm (packet7C3NativeModeMomentum G L
        (packet7C3SeedJetLabel G ((irEquiv c L).symm (i k)).2 (p k),
          ((irEquiv c L).symm (i k)).1)) ≤ R

/-- The conserved half of the signed-sum identity: at retained coordinates with zero signed torus
momentum and flavour-neutral labels, the plane label terms sum to the symbol of the kernel. -/
@[expose] def FirstShellConservedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p) :
    Prop :=
  let c := packet7InitialRadius G
  let C := (nativePositionTrackLabels B 1).2
  ∀ᶠ L : ℝ in atTop, ∀ _hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L 1 Z) =
        (basis _).coord u Z) →
      let m k := (irEquiv c L).symm (i k)
      let α k := packet7C3SeedJetLabel G (m k).2 (p k)
      let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
      (∑ k, packet7C3RetainedPhaseSign (!(p k)) •
        referenceDensityShellMomentum (c / 2 * L) (m k).1.val) = 0 →
      (∑ k, referenceFlavorCharge (α k)) = 0 →
      HasSum (fun l => (packet7C3SeedPhysicalFactor G (n + 2) : ℂ) *
          planeLabelTerm G (C.degree 0) (C.colors 0) (C.directions 0) (V 0) (n + 2) l α q)
        (K.symbol (n + 1) α q)

/-- Coordinate form of the support half: at a retained coordinate, the nonconserved and
non-neutral cases are settled by the exact momentum support and flavour neutrality of the kernel,
and the remaining case is the conserved hypothesis. -/
theorem firstShell_coordinate_of_conserved {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (R : ℝ)
    (hFlav : K.ReferenceFlavorNeutral) (hSupp : K.ExactMomentumSupport R)
    {I : Type*} {n : ℕ} (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : ∀ k, momentumNorm (q k) ≤ R) (P : Prop) (dec₁ : Decidable P)
    (dec₂ : Decidable (InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k)))
    (hP : P ↔ (∑ k, jetLabelSign (α k) • q k) = 0)
    (F : I → ℂ) (hF : (∑ k, referenceFlavorCharge (α k)) ≠ 0 → ∀ l, F l = 0)
    (hC : P → (∑ k, referenceFlavorCharge (α k)) = 0 → HasSum F (K.symbol (n + 1) α q)) :
    HasSum (fun l => @ite _ P dec₁ (F l) 0)
      (@ite _ (InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k)) dec₂
        (K.symbol (n + 1) α q) 0) := by
  by_cases hS : P
  · have hfun : (fun l => @ite _ P dec₁ (F l) 0) = F := by
      funext l
      exact if_pos hS
    rw [hfun]
    by_cases hn : ∑ k, referenceFlavorCharge (α k) = 0
    · have hH : ∑ k, infraredPhysicalMomenta p α q k = 0 := by
        rw [infraredPhysicalMomenta_sum_of_neutral p α q hn]
        exact hP.mp hS
      have hrec : InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k) := by
        rw [hH]
        exact ⟨0, 0, by ext <;> simp⟩
      rw [if_pos hrec]
      exact hC hS hn
    · have h0 : K.symbol (n + 1) α q = 0 := symbol_eq_zero_of_not_flavorNeutral K hFlav α q hn
      rw [h0]
      have hF0 : F = fun _ => 0 := funext (hF hn)
      rw [hF0]
      simp only [ite_self]
      exact hasSum_zero
  · have hfun : (fun l => @ite _ P dec₁ (F l) 0) = fun _ => 0 := by
      funext l
      exact if_neg hS
    rw [hfun]
    by_cases hrec : InfraredReciprocalMomentum (∑ k, infraredPhysicalMomenta p α q k)
    · have h0 : K.symbol (n + 1) α q = 0 :=
        symbol_eq_zero_of_nonconserved K R hFlav hSupp α q hq hrec (fun h0 => hS (hP.mpr h0))
      rw [if_pos hrec, h0]
      exact hasSum_zero
    · rw [if_neg hrec]
      exact hasSum_zero

/-- The signed-sum identity follows from its conserved half, the exact momentum support and flavour
neutrality of the kernel, the flavour neutrality of the plane rows, and the momentum bound of the
retained modes. The nonconserved and non-neutral retained coordinates are handled here. -/
theorem firstShellSignedSums_of_conservedSums
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (K : JetKernel G.shell.p)
    (R : ℝ) (hFlav : K.ReferenceFlavorNeutral) (hSupp : K.ExactMomentumSupport R)
    (hNeut : ∀ l, PlaneFlavourNeutral G ((nativePositionTrackLabels B 1).2.colors 0 l) ∨
      V 0 l = 0)
    (hR : FirstShellRetainedMomentaBound G R) (hCons : FirstShellConservedSums B G V K) :
    FirstShellSignedSums B G V K := by
  classical
  unfold FirstShellSignedSums
  simp only []
  filter_upwards [hR, hCons] with L hRL hCL
  intro hT n u hn i p hu hMask
  have hq := hRL hT n u hn i p hu hMask
  have hC := hCL hT n u hn i p hu hMask
  simp only [] at hC
  exact firstShell_coordinate_of_conserved K R hFlav hSupp _ _ hq _ _ _
    ((retained_signedMomentum_zero_iff G L (fun k => ((irEquiv (packet7InitialRadius G) L).symm
      (i k)).1.val) (fun k => ((irEquiv (packet7InitialRadius G) L).symm (i k)).2) p))
    _ (fun hn l => by
      rw [planeLabelTerm_eq_zero_of_not_neutral G _ _ _ _ _ l (hNeut l) _ _ hn, mul_zero])
    hC

end TiltedIsing.Impl.Reference.Packet7R1
