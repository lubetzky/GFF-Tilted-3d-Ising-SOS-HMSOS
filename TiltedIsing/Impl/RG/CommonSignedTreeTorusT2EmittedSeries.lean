-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeDegreeMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumCount
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Native emitted degree sums for arbitrary ordered source words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

theorem physicalT2_inputReserve_of_sectorMass
    (M : ℕ) (U : SourceWord → Raw) (κ : ℝ) {ρ s x : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hSector : ∀ {m : ℕ}, m ≤ M → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x) :
    let J := Σ m : Fin (M+1), Fin m.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow U u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z
    ∃ (t : ℝ) (A : ℕ → ℝ), 0 < t ∧ t ≤ 1 ∧
      t = min 1 ((x-ordinary)/(1+total)) ∧ (∀ n, 0 ≤ A n) ∧
      Summable A ∧ (∑' n, A n) ≤ x ∧
      ∀ {m : ℕ}, m ≤ M → ∀ (typ : Fin m → Fin 3) n,
        let row := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
        Summable row ∧
          ((ρ * Real.sqrt s)^(n+2) / s^2) * (∑' z, row z) ≤ t⁻¹^m * A n := by
  intro I T O
  let F (n : ℕ) := (ρ * Real.sqrt s)^(n+2) / s^2
  let E (n : ℕ) := ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)
  have hF (n) : 0 < F n := by unfold F; positivity
  have hE (n) : F n = E n := by
    unfold F E
    rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
    ring
  let row (i : I) (n : ℕ) := correctionRelativeSourceMass U (0 : Fin (n+2)) i.2 κ s
  let mass (i : I) (n : ℕ) := F n * ∑' z, row i n z
  have hr₀ (i : I) (n) (z) : 0 ≤ row i n z := by
    unfold row correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hM₀ (i n) : 0 ≤ mass i n := mul_nonneg (hF n).le (tsum_nonneg (hr₀ i n))
  have hMass (i : I) :
      (∀ n, Summable (row i n)) ∧ Summable (mass i) ∧
        (∑' n, mass i n) = ∑' z, correctionSectorRow U i.2 κ ρ s z := by
    have h : Summable (correctionSectorRow U i.2 κ ρ s) :=
      hSector (by have := i.1.isLt; omega) i.2
    have he (n) (z : CorrectionPositiveWord n i.1.val) :
        correctionSectorRow U i.2 κ ρ s ⟨n,z⟩ = F n * row i n z := by
      rw [hE]
      rfl
    have h' : Summable (fun u : Σ n, CorrectionPositiveWord n i.1.val => F u.1 * row i u.1 u.2) :=
      h.congr fun u => he u.1 u.2
    have hFib := (summable_sigma_of_nonneg (fun u : Σ n, CorrectionPositiveWord n i.1.val =>
      mul_nonneg (hF u.1).le (hr₀ i u.1 u.2))).mp h'
    have heq (n) : (∑' z, F n * row i n z) = mass i n := by rw [tsum_mul_left]
    refine ⟨fun n => (summable_mul_left_iff (hF n).ne').mp (hFib.1 n),
      hFib.2.congr heq, ?_⟩
    rw [h.tsum_sigma]
    exact tsum_congr fun n => (heq n).symm.trans (tsum_congr fun z => (he n z).symm)
  let ordinary := mass (⟨0, fun j => j.elim0⟩ : I)
  let marked (n : ℕ) := ∑ i : I, mass i n
  have hMarked : Summable marked := summable_sum fun i _ => (hMass i).2.1
  have hMarked₀ (n) : 0 ≤ marked n := Finset.sum_nonneg fun i _ => hM₀ i n
  have hMarkedTotal : 0 ≤ ∑' n, marked n := tsum_nonneg hMarked₀
  have hOne (i n) : mass i n ≤ marked n := Finset.single_le_sum (f := fun i : I => mass i n)
    (fun i _ => hM₀ i n) (Finset.mem_univ i)
  have hOrd' : (∑' n, ordinary n) < x :=
    (hMass ⟨0, fun j => j.elim0⟩).2.2.trans_lt hOrd
  let t := min 1 ((x - ∑' n, ordinary n) / (1 + ∑' n, marked n))
  let A (n : ℕ) := ordinary n + t * marked n
  have hT : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hOrd')
    (by positivity [hMarkedTotal]))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have hA (n) : 0 ≤ A n := add_nonneg (hM₀ _ _) (mul_nonneg hT.le (hMarked₀ n))
  have hAs : Summable A := (hMass ⟨0, fun j => j.elim0⟩).2.1.add (hMarked.mul_left t)
  have hTot : (∑' n, marked n) = T := by
    unfold marked T
    rw [Summable.tsum_finsetSum (fun i _ => (hMass i).2.1)]
    apply Finset.sum_congr rfl
    intro i _
    exact (hMass i).2.2
  refine ⟨t,A,hT,ht₁,?_,hA,hAs,?_,?_⟩
  · unfold t
    rw [hTot, (hMass ⟨0, fun j => j.elim0⟩).2.2]
    rfl
  · dsimp only [A]
    rw [Summable.tsum_add (hMass ⟨0, fun j => j.elim0⟩).2.1 (hMarked.mul_left t), tsum_mul_left]
    have h := (le_div_iff₀ (by positivity [hMarkedTotal] :
      0 < 1 + ∑' n, marked n)).mp (min_le_right 1 ((x - ∑' n, ordinary n) / (1 + ∑' n, marked n)))
    change t * (1 + ∑' n, marked n) ≤ _ at h
    linarith
  · intro m hm typ n
    let i : I := ⟨⟨m, by omega⟩, typ⟩
    refine ⟨(hMass i).1 n, ?_⟩
    change mass i n ≤ t⁻¹^m * A n
    by_cases h₀ : m = 0
    · subst m
      have hi : i = ⟨0, fun j => j.elim0⟩ := by
        have ht : typ = fun j : Fin 0 => j.elim0 := funext fun j => j.elim0
        subst typ
        rfl
      rw [hi, pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hT.le (hMarked₀ n))
    · have hInv : 1 ≤ t⁻¹ := (one_le_inv₀ hT).2 ht₁
      calc
        mass i n ≤ marked n := hOne i n
        _ ≤ t⁻¹ * A n := by
          apply (le_inv_mul_iff₀ hT).2
          exact le_add_of_nonneg_left (hM₀ _ _)
        _ ≤ t⁻¹^m * A n :=
          mul_le_mul_of_nonneg_right (by
            simpa only [pow_one] using pow_le_pow_right₀ hInv (show 1 ≤ m by omega)) (hA n)

theorem physicalT2_jointMass_le_of_degreeMass
    {m : ℕ} (X : (r : ℕ) → (Fin m → Fin (r+1)) → (Fin (r+1) → ℕ) → Type*)
    (row : (Σ r, Σ owner, Σ degree, X r owner degree) → ℝ)
    (h₀ : ∀ u, 0 ≤ row u) {C lam x : ℝ} (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hsmall : 2*lam*x < 1) (A : ℕ → ℝ) (hA₀ : ∀ k, 0 ≤ A k)
    (hA : Summable A) (hAx : ∑' k, A k ≤ x)
    (hDegree : ∀ r (owner : Fin m → Fin (r+1)) (degree : Fin (r+1) → ℕ),
      let mass (u : X r owner degree) := row ⟨r,owner,degree,u⟩
      Summable mass ∧ (∑' u, mass u) ≤ sourceAllocationFactor owner * C * lam^r * ∏ i, A (degree i)) :
    Summable row ∧ (∑' u, row u) ≤ (2 : ℝ)^m*C*x / (1-2*lam*x) := by
  let P (r : ℕ) (d : Fin (r+1) → ℕ) := ∏ i, A (d i)
  have hP₀ r d : 0 ≤ P r d := Finset.prod_nonneg (fun i _ => hA₀ (d i))
  have hP (r : ℕ) : Summable (P r) ∧ (∑' d, P r d) ≤ x^(r+1) := by
    have h := Interface.interfaceGas_tsum_finPi_prod (r+1) (fun _ => ℕ)
      (fun _ => A) (fun _ => by simpa only [Real.norm_of_nonneg (hA₀ _)] using hA)
    refine ⟨h.1.congr (fun d => Real.norm_of_nonneg (hP₀ r d)), h.2.le.trans ?_⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (tsum_nonneg hA₀) hAx _
  let B (r : ℕ) (owner : Fin m → Fin (r+1)) := sourceAllocationFactor owner * C * lam^r
  let R (r : ℕ) (owner : Fin m → Fin (r+1)) (u : Σ d, X r owner d) := row ⟨r,owner,u⟩
  have hOwner r owner : Summable (R r owner) ∧ (∑' u, R r owner u) ≤ B r owner * x^(r+1) := by
    have hB : 0 ≤ B r owner := mul_nonneg
      (mul_nonneg (sourceAllocationFactor_le_one owner).1 hC) (pow_nonneg hlam _)
    have hF d := hDegree r owner d
    have hBound := (hP r).1.mul_left (B r owner)
    have hDs := hBound.of_nonneg_of_le
      (fun d => tsum_nonneg (fun u => h₀ ⟨r,owner,d,u⟩)) (fun d => (hF d).2)
    have hS := (summable_sigma_of_nonneg (fun u => h₀ ⟨r,owner,u⟩)).mpr
      ⟨fun d => (hF d).1, hDs⟩
    refine ⟨hS, ?_⟩
    rw [hS.tsum_sigma]
    refine (hDs.tsum_le_tsum (fun d => (hF d).2) hBound).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hP r).2 hB
  let a (r : ℕ) := (2 : ℝ)^m*C*x * (2*lam*x)^r
  have ha : Summable a := (summable_geometric_of_lt_one (by positivity) hsmall).mul_left _
  let F (r : ℕ) (u : Σ owner, Σ degree, X r owner degree) := row ⟨r,u⟩
  have hF r : Summable (F r) ∧ (∑' u, F r u) ≤ a r := by
    have h := (summable_sigma_of_nonneg (fun u => h₀ ⟨r,u⟩)).mpr
      ⟨fun o => (hOwner r o).1, Summable.of_finite⟩
    refine ⟨h, ?_⟩
    rw [h.tsum_sigma, tsum_fintype]
    refine (Finset.sum_le_sum (fun o _ => (hOwner r o).2)).trans ?_
    simp only [B, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sourceAllocationFactor_sum_le m r) hC) (pow_nonneg hlam _)) (pow_nonneg hx _)).trans_eq ?_
    unfold a
    simp only [pow_add, mul_pow, pow_succ x]
    ring
  have hArity := ha.of_nonneg_of_le (fun r => tsum_nonneg (fun u => h₀ ⟨r,u⟩))
    (fun r => (hF r).2)
  have h := (summable_sigma_of_nonneg h₀).mpr ⟨fun r => (hF r).1, hArity⟩
  refine ⟨h, ?_⟩
  rw [h.tsum_sigma]
  refine (hArity.tsum_le_tsum (fun r => (hF r).2) ha).trans_eq ?_
  unfold a
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hsmall, div_eq_mul_inv]

private theorem physicalT2_applyScalarReserve {r n m : ℕ} {a gain lam t B A y : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ gain) (hl : 0 ≤ lam)
    (hB : B ≤ t⁻¹^m * A)
    (hy : ((r+1).factorial : ℝ)⁻¹ * y ≤ (gain * B) * (2 : ℝ)^n * lam^r) :
    a / ((r+1).factorial : ℝ) * y ≤ a * (gain * (2 : ℝ)^n * t⁻¹^m) * lam^r * A := by
  calc
    _ = a * (((r+1).factorial : ℝ)⁻¹ * y) := by ring
    _ ≤ a * ((gain * B) * (2 : ℝ)^n * lam^r) := mul_le_mul_of_nonneg_left hy ha
    _ = (a * (gain * (2 : ℝ)^n * lam^r)) * B := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)

/-- Sum the compatible contractions in a fixed complete degree vector
and at a fixed labelled source allocation. The position sum uses the
anchored child masses, and the complementary slot count contributes
one factor of the Gram-to-degree ratio for each contracted occurrence. -/
theorem physicalT2_degreeProfile_mass_le_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ t : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (ht : 0 < t) (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hInput : ∀ {l : ℕ}, l ≤ m → ∀ (typ : Fin l → Fin 3) n,
      let child := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(n+2) / s^2) * (∑' z, child z) ≤ t⁻¹^l * A n)
    {r n : ℕ} (degree : Fin (r+1) → ℕ) (typ : Fin m → Fin 3)
    (owner : Fin m → Fin (r+1)) :
    let P := EmittedNativeDegreeProfile degree n
    let d (v : P) := emittedNativeDegreeDatum v
    let pin (v : P) : Fin (d v).external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two (d v).nonconstant⟩
    let R (v : P) := emittedNativeAllocatedDatumRow g U (d v) (pin v) typ owner κ s
    let row (v : Σ v : P, CorrectionRetainedWord (pin v) m) :=
      (sourceAllocationFactor owner / ((r+1).factorial : ℝ)) * R v.1 v.2
    Summable row ∧ (∑' v, row v) ≤ sourceAllocationFactor owner *
      (s^2 / (ρ*Real.sqrt s)^n * (2 : ℝ)^n * t⁻¹^m) * (Ci/Cg)^r * ∏ i, A (degree i) := by
  intro P d pin R row
  have hs := G.scale_pos
  choose count labels hList using emittedNative_allocation_enumeration owner
  let src (i : Fin (r+1)) := fun j => typ (labels i j).val
  have hc (i) : count i = Fintype.card {j : Fin m // owner j = i} := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels i)
  have hcard (i) : count i ≤ m := by
    rw [hc]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : {j : Fin m // owner j = i} → Fin m) Subtype.val_injective
  have hcount : ∑ i, count i = m := by
    simp_rw [hc]
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
  let child (i : Fin (r+1)) :=
    correctionRelativeSourceMass U (0 : Fin (degree i+2)) (src i) κ s
  let B (i : Fin (r+1)) := (ρ * Real.sqrt s)^(degree i+2) * (∑' z, child i z) / s^2
  have hB₀ (i) : 0 ≤ B i := by
    unfold B
    apply div_nonneg (mul_nonneg (by positivity) _) (sq_nonneg _)
    apply tsum_nonneg
    intro z
    unfold child correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hB : (∏ i, B i) ≤ t⁻¹^m * ∏ i, A (degree i) := by
    refine (Finset.prod_le_prod₀ (g := fun i => t⁻¹^(count i) * A (degree i)) (fun i _ => hB₀ i)
      (fun i _ => by
        unfold B
        rw [← div_mul_eq_mul_div]
        exact (hInput (hcard i) (src i) (degree i)).2)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcount]
  have hChild (i : Fin (r+1)) : Summable (child i) := (hInput (hcard i) (src i) (degree i)).1
  have hP (v : P) : Summable (R v) := (emittedNative_profileColor_mass_le_of_relativeChildren
    G hCi hCg hρ U hU degree v.1.val v.2.1 typ owner count labels (fun v i => hList i v)
    hChild).1 v.2.2
  let fac := sourceAllocationFactor owner / ((r+1).factorial : ℝ)
  have hf : 0 ≤ fac := div_nonneg (sourceAllocationFactor_le_one owner).1 (by positivity)
  have hR₀ (v : P) (z : CorrectionRetainedWord (pin v) m) : 0 ≤ R v z := by
    unfold R emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    positivity
  have hS : Summable row ∧ (∑' v, row v) = fac * (∑ v : P, ∑' z, R v z) :=
    sum_weighted_fintype_sigma R fac hf hR₀ hP
  refine ⟨hS.1, ?_⟩
  rw [hS.2]
  let gain := s^2 / (ρ*Real.sqrt s)^n
  let lineRatio := Ci/Cg
  let τ := Real.sqrt Cg/ρ
  have hG : 0 ≤ gain := by unfold gain; positivity
  have hProd : 0 ≤ ∏ i, B i := Finset.prod_nonneg fun i _ => hB₀ i
  have hT : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hl : 0 ≤ lineRatio := div_nonneg hCi hCg.le
  have hOne (ret : {ret // ret ∈ (jetKernelOneStepRetainedBox degree).filter (fun e => ∑ i, e i = n)})
      (S : JetKernelOneStepSelections (fun i => degree i+2) ret.val) :
      (∑ b, ∑' z, R ⟨ret,S,b⟩ z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i+2-ret.val i)) : ℝ) *
          ((gain * ∏ i, B i) * lineRatio^r * ∏ i, τ^(degree i+2-ret.val i)) := by
    have h := (emittedNative_profileColor_mass_le_of_relativeChildren G hCi hCg hρ U hU
      degree ret.val S typ owner count labels (fun v i => hList i v)
      hChild).2
    dsimp only at h
    have he := (Finset.mem_filter.mp ret.property).2
    rw [he] at h
    exact h.trans_eq (by
      change _ * (gain * lineRatio^r * ∏ i, τ^(degree i+2-ret.val i)) * (∏ i, B i) = _
      ring)
  have hSum := emittedNative_sum_profileCount degree (fun v => ∑' z, R v z)
    hT hτ hl (mul_nonneg hG hProd) hOne
  exact physicalT2_applyScalarReserve (sourceAllocationFactor_le_one owner).1 hG hl hB hSum

/-- The relative emitted carrier at one retained mask and jet datum. -/
abbrev PhysicalT2NativeDatumWord {r n : ℕ} {degree : Fin (r+1) → ℕ} (m : ℕ)
    (v : EmittedNativeDegreeProfile degree n) :=
  CorrectionRetainedWord
    (⟨0, lt_of_lt_of_le Nat.zero_lt_two (emittedNativeDegreeDatum v).nonconstant⟩ :
      Fin (emittedNativeDegreeDatum v).external) m

/-- The native allocated row includes the connected order factorial and
the source allocation factor. The retained permutation average and
field factorial are in the expansion and the relative weight. -/
@[expose] noncomputable def physicalT2_nativeSeriesRow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (κ s : ℝ) {m : ℕ} (typ : Fin m → Fin 3) (n : ℕ)
    (u : Σ r : ℕ, Σ owner : Fin m → Fin (r+1), Σ degree : Fin (r+1) → ℕ,
      Σ v : EmittedNativeDegreeProfile degree n, PhysicalT2NativeDatumWord m v) : ℝ :=
  let d := emittedNativeDegreeDatum u.2.2.2.1
  sourceAllocationFactor u.2.1 / ((u.1+1).factorial : ℝ) *
    emittedNativeAllocatedDatumRow g U d ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
      typ u.2.1 κ s u.2.2.2.2

/-- The absolute native series at a fixed emitted degree has the same
order margin as the corrected vacuum sum. The loss apart from the
source reserve is exactly the engineering factor of the emitted sector. -/
theorem physicalT2_nativeSeries_mass_le_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ x : ℝ} {m : ℕ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (hsmall : 2*(Ci/Cg)*x < 1)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hSector : ∀ {l : ℕ}, l ≤ m → ∀ typ : Fin l → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x)
    (typ : Fin m → Fin 3) (n : ℕ) :
    let row := physicalT2_nativeSeriesRow g U κ s typ n
    let J := Σ l : Fin (m+1), Fin l.val → Fin 3
    let total := ∑ u : J, ∑' z, correctionSectorRow U u.2 κ ρ s z
    let ordinary := ∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = min 1 ((x-ordinary)/(1+total)) ∧ Summable row ∧
      (∑' u, row u) ≤ (2 : ℝ)^m*(s^2 / (ρ*Real.sqrt s)^n * (2 : ℝ)^n * t⁻¹^m)*x /
        (1-2*(Ci/Cg)*x) := by
  intro row J total ordinary
  obtain ⟨t,A,ht,ht₁,htEq,hA,hAs,hAx,hInput⟩ :=
    physicalT2_inputReserve_of_sectorMass m U κ hρ G.scale_pos hSector hOrd
  have hx : 0 ≤ x := (tsum_nonneg hA).trans hAx
  let X (_r : ℕ) (_owner : Fin m → Fin (_r+1)) (degree : Fin (_r+1) → ℕ) :=
    Σ v : EmittedNativeDegreeProfile degree n, PhysicalT2NativeDatumWord m v
  let C := s^2 / (ρ*Real.sqrt s)^n * (2 : ℝ)^n * t⁻¹^m
  have hs := G.scale_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have h0 (u) : 0 ≤ row u := by
    unfold row physicalT2_nativeSeriesRow emittedNativeAllocatedDatumRow correctionRetainedWordWeight
      vacuumPlanarCorrectionDatumEnvelope
    exact mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2.1).1 (by positivity)) (by positivity)
  have h := physicalT2_jointMass_le_of_degreeMass X row h0 hC (div_nonneg hCi hCg.le)
    hx hsmall A hA hAs hAx (fun r owner degree =>
      physicalT2_degreeProfile_mass_le_of_inputReserve G hCi hCg hρ hτ ht A hA U hU
        hInput degree typ owner)
  exact ⟨t,ht,ht₁,htEq,h.1,h.2⟩

end TiltedIsing.Impl.RG.Packet3
