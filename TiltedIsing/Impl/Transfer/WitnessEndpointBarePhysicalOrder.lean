-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalCount
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedOrderMass
import Mathlib.Tactic

/-! # The summed nonconstant mass of the physical mixed bare shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Sum the physical half-scale coefficient masses for the mixed bare
shell over all nonlinear orders, placements, degrees and selections.
One chart discrepancy remains in the bound. The initial scale is held
fixed here, so the normalized output records its explicit \(s^{-2}\)
conversion from the bare single-insertion norm (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedPhysicalMass_le_of_anchoredNorm
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (v : HexCoord)
    (hv : (v : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ)
    (hs : 0 < s) (hGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hscale : ρ * Real.sqrt s ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a)
    (pivot : (l : Fin (2 * n)) → Fin (l.val + 1)) (F : Finset ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ ω z, ‖τ ω z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H) :
    let Γ := torusFirstStepModePeriodLattice T
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * (Real.sqrt cGram / ρ) ≤ 1 →
    Λ * max ‖X‖ ‖U‖ / 2 < 1 →
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let anchor := ((-torusFirstStepModeCoordinates v : HexCoord) : Q[Γ])
    let L (k : ℕ) := ∑ root : Fin (k + 1 + 1), ∑ err ∈ Finset.univ.erase root,
      ∑ l : Fin (2 * n), ∑ f : Fin (k + 1) → {j // j ∈ F},
        if 0 < l.val then
          witnessEndpointBareMixedSelectionMass y rB rW out Y
            (root.insertNth (l.val - 1) (fun j => (f j).val))
            root err anchor τ g κ ρ s cGram ζ X U
        else 0
    Summable L ∧ (∑' k, L k) ≤ (s ^ 2)⁻¹ *
      (Λ * singleInsertionNorm out a c₀ x Y * ‖X - U‖ / (1 - Λ * max ‖X‖ ‖U‖ / 2)) := by
  intro Γ J hline hgram hA hB hreserve hsmall rB rW anchor L
  let b := 1 / Real.sqrt (2 * ‖ζ‖)
  let t := Real.sqrt cGram / ρ
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hc₁ : 0 ≤ c₁ := (mul_nonneg hρ.le (Real.sqrt_nonneg _)).trans hscale
  let rootMass (m : ℕ) (pin : Fin m) :=
    ∑ z : Fin m → JetLeg × Q[Γ],
      (((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2)) *
        finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z pin).2)) *
      ‖∑ j : WitnessBareSiteWords n, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0‖
  let U' {k : ℕ} (root err : Fin (k + 1 + 1)) (i : Fin (k + 1 + 1)) :=
    if i = err then X - U else if i.val < err.val then X else U
  let G {k : ℕ} (root err : Fin (k + 1 + 1)) (l : Fin (2 * n))
      (f : Fin (k + 1) → {j // j ∈ F}) :=
    jetKernelOneStepCountedBranching
      (root.insertNth (l.val + 1) (fun j => (f j).val + 2)) b t Λ *
    ((s ^ 2 * c₁ ^ (l.val + 1) * rootMass (l.val + 1) (pivot l)) *
      ∏ j, finiteVolumeJetChartDegreeMass Γ (U' root err (root.succAbove j)) (f j).val)
  let M (k : ℕ) := ∑ root : Fin (k + 1 + 1), ∑ err ∈ Finset.univ.erase root,
    ∑ l : Fin (2 * n), ∑ f : Fin (k + 1) → {j // j ∈ F}, G root err l f
  have hrootPos (m : ℕ) (pin : Fin m) : 0 ≤ rootMass m pin := by
    unfold rootMass finiteVolumeJetBBFPositionWeight finiteVolumeJetBBFLineWeight
    exact Finset.sum_nonneg fun z _ => by positivity
  have hdegreePos (Z : FiniteVolumeJetChart Γ) (m : ℕ) :
      0 ≤ finiteVolumeJetChartDegreeMass Γ Z m :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcountPos (k : ℕ) (d' : Fin (k + 1 + 1) → ℕ) :
      0 ≤ jetKernelOneStepCountedBranching d' b t Λ := by
    unfold jetKernelOneStepCountedBranching
    positivity
  have hG (k : ℕ) (root err : Fin (k + 1 + 1)) (l : Fin (2 * n))
      (f : Fin (k + 1) → {j // j ∈ F}) : 0 ≤ G root err l f :=
    mul_nonneg (hcountPos k _) (mul_nonneg
      (mul_nonneg (by positivity) (hrootPos _ _))
      (Finset.prod_nonneg fun j _ => hdegreePos _ _))
  have hpoint (k : ℕ) (root err : Fin (k + 1 + 1)) (l : Fin (2 * n))
      (f : Fin (k + 1) → {j // j ∈ F}) :
      (if 0 < l.val then
        witnessEndpointBareMixedSelectionMass y rB rW out Y
          (root.insertNth (l.val - 1) (fun j => (f j).val))
          root err anchor τ g κ ρ s cGram ζ X U
      else 0) ≤ (s ^ 2)⁻¹ * G root err l f := by
    by_cases hl : 0 < l.val
    · rw [ite_eq_left hl]
      let d' : Fin (k + 1 + 1) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
      have hlen : d' root + 2 = l.val + 1 := by
        simp only [d', Fin.insertNth_apply_same]
        omega
      have hfields : (fun i => d' i + 2) =
          root.insertNth (l.val + 1) (fun j => (f j).val + 2) := by
        funext i
        induction i using root.succAboveCases
        · simpa only [Fin.insertNth_apply_same] using hlen
        · simp only [d', Fin.insertNth_apply_succAbove]
      let pin := Fin.cast hlen.symm (pivot l)
      have hmass : rootMass (d' root + 2) pin = rootMass (l.val + 1) (pivot l) := by
        have heq (m m' : ℕ) (h : m = m') (p : Fin m') :
            rootMass m (Fin.cast h.symm p) = rootMass m' p := by subst m'; rfl
        exact heq _ _ hlen (pivot l)
      let ord (i : Fin (k + 1 + 1)) := finiteVolumeJetChartDegreeMass Γ (U' root err i) (d' i)
      have hord : (∏ i ∈ Finset.univ.erase root, ord i) =
          ∏ j, finiteVolumeJetChartDegreeMass Γ (U' root err (root.succAbove j)) (f j).val := by
        have he : (Finset.univ : Finset (Fin (k + 1))).map root.succAboveEmb =
            Finset.univ.erase root := by
          ext i
          induction i using root.succAboveCases
          · simp [Fin.succAbove_ne]
          · rename_i j
            constructor
            · intro _
              exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩
            · intro _
              exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
        rw [← he, Finset.prod_map]
        apply Finset.prod_congr rfl
        intro j _
        simp only [ord, Fin.succAboveEmb_apply, d', Fin.insertNth_apply_succAbove]
      have h := witnessEndpoint_bareMixedSelectionMass_le_of_quotientBounds y rB rW out Y d' root err
        pin anchor τ hτ g κ ρ s cGram Λ hκ hρ hs hGram hΛ ζ hζ X U A B hline hgram hA hB
      change witnessEndpointBareMixedSelectionMass y rB rW out Y d' root err anchor
          τ g κ ρ s cGram ζ X U ≤
        jetKernelOneStepCountedBranching (fun i => d' i + 2) b t Λ *
          (((ρ * Real.sqrt s) ^ (d' root + 2) * rootMass (d' root + 2) pin) *
            ∏ i ∈ Finset.univ.erase root, ord i) at h
      rw [hfields, hmass, hord, hlen] at h
      refine h.trans ?_
      let f' : Fin (k + 1 + 1) → ℕ := root.insertNth (l.val + 1) (fun j => (f j).val + 2)
      let m := rootMass (l.val + 1) (pivot l)
      let P := ∏ j, finiteVolumeJetChartDegreeMass Γ (U' root err (root.succAbove j)) (f j).val
      have hco : (ρ * Real.sqrt s) ^ (l.val + 1) ≤ c₁ ^ (l.val + 1) :=
        pow_le_pow_left₀ (mul_nonneg hρ.le (Real.sqrt_nonneg _)) hscale _
      calc
        _ ≤ jetKernelOneStepCountedBranching f' b t Λ * ((c₁ ^ (l.val + 1) * m) * P) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hco (hrootPos _ _))
              (Finset.prod_nonneg fun j _ => hdegreePos _ _)) (hcountPos k _)
        _ = _ := by
          change _ = (s ^ 2)⁻¹ *
            (jetKernelOneStepCountedBranching f' b t Λ * ((s ^ 2 * c₁ ^ (l.val + 1) * m) * P))
          field_simp [hs.ne']
    · rw [ite_eq_right hl]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hG k root err l f)
  have hL (k : ℕ) : 0 ≤ L k := by
    refine Finset.sum_nonneg fun root _ => Finset.sum_nonneg fun err _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun f _ => ?_
    split_ifs
    · exact witnessEndpoint_bareMixedSelectionMass_nonneg y rB rW out Y _ root err anchor τ g
        κ ρ s cGram hρ hs ζ X U
    · exact le_rfl
  have hLM (k : ℕ) : L k ≤ (s ^ 2)⁻¹ * M k := by
    dsimp only [L, M]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun root _ => Finset.sum_le_sum fun err _ =>
      Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun f _ => hpoint k root err l f
  obtain ⟨hsum, hbound⟩ :
      Summable M ∧ (∑' k, M k) ≤
        Λ * singleInsertionNorm out a c₀ x Y * ‖X - U‖ / (1 - Λ * max ‖X‖ ‖U‖ / 2) :=
    witnessEndpoint_bareMixedCountedMass_le_of_anchoredNorm y cut out grid p Y hY x v hv base hbase
      a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha pivot F X U b t Λ hb ht hΛ hreserve hsmall
  have hmajor := hsum.mul_left (s ^ 2)⁻¹
  have hsumL := hmajor.of_nonneg_of_le hL hLM
  refine ⟨hsumL, (hsumL.tsum_le_tsum hLM hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (sq_nonneg _))

end TiltedIsing.Impl.Transfer
