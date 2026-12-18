-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Separate flavor conservation through the recursion -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The old and new endpoints have identical charge support. The
phase factor is invertible on every ordered lattice word. -/
private theorem phaseZeroPrepared_zero_neutral_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.sourcePrepared
      0 w n a x = 0 := by
  classical
  let G := physicalNativeShellChart A
  let M := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
  let B := (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive
  have hM : M.sourcePrepared 0 w n a x = 0 :=
    packet8RouteBReferenceMixedRun_prepared_zero_neutral_of_orderSupport A b g c V hfin hV
      w n a x ha
  change B.sourcePrepared 0 w n a x = 0
  cases w with
  | nil => exact hM
  | cons e es =>
    rw [M.sourcePrepared_zero_eq_endpoint rfl] at hM
    rw [B.sourcePrepared_zero_eq_endpoint rfl]
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let t := ∏ i, renormalizedLatticeCharacter
      (referencePlanar_legMomentum G.shell.p (a i).1) (x i)
    have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)
    change (1 + nativeStepRatio G g 0)⁻¹ ^ (n / 2) *
      routeBReferenceMixedSource G b g c W (e, es) n a x = 0 at hM
    rw [routeBReferenceMixedSource_eq_phaseZero_mul, ← mul_assoc] at hM
    have h := (mul_eq_zero.mp hM).resolve_right ht
    change ((e :: es).length.factorial : ℂ)⁻¹ *
      ((1 + nativeStepRatio G g 0)⁻¹ ^ (n / 2) *
        routeBReferencePhaseZeroSource G b g c W (e, es) n a x) = 0
    rw [h, mul_zero]

private theorem phaseZero_ordinaryPrefix_eq_mixed
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (k : ℕ) :
    (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.ordinaryPrefix k =
      (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive.ordinaryPrefix k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Item5PrimitivePrefix.ordinaryPrefix, ih]
    rfl

/-- Previous-shell contractions, singleton Taylor subtraction and the
diagonal local restore preserve the separate flavor support on the
actual marked prefix. The empty prepared word supplies the ordinary input. -/
theorem packet8RouteBReferencePhaseZeroTaylorRun_prepared_neutral_of_orderSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (ha : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
    (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.sourcePrepared k w n a x = 0 := by
  let B := (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive
  let D := physicalKernelChart A false
  induction k generalizing w n with
  | zero =>
    exact phaseZeroPrepared_zero_neutral_of_orderSupport A b g c V hfin hV
      w n a x ha
  | succ k ih =>
    change B.sourcePrepared (k+1) w n a x = 0
    cases w with
    | nil =>
      let M := (packet8RouteBReferenceMixedRun A b g c V hfin).toPrimitive
      change (D.input (B.state (k+1)).1 (B.ordinaryPrefix (k+1))).value n a x = 0
      rw [show B.ordinaryPrefix (k+1) = M.ordinaryPrefix (k+1) from
        phaseZero_ordinaryPrefix_eq_mixed A b g c V hfin (k+1)]
      exact packet8RouteBReferenceMixedRun_ordinary_neutral_of_orderSupport
        A b g c V hfin hV hratio (k+1) n a x ha
    | cons e es =>
      have hG (l m) (h : (B.paired k).value l m ≠ 0) :
          referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
        change ((packet8RouteBReferencePhaseZeroRun A b g c V hfin).toPrimitive.paired k).value l m ≠ 0 at h
        rw [packet8RouteBReferencePhaseZeroRun_paired A b g c V hfin k,
          packet8RouteBReferenceRun_paired A g c V hfin k (hratio k)] at h
        exact sourceRGShellPairing_referenceFlavorCharge (physicalNativeShellChart A) _ l m h
      have hU : ∀ w n (a : Fin n → JetLeg) x,
          (∑ i, referenceFlavorCharge (a i).1) ≠ 0 →
          orderedField (B.paired k) (B.sourcePrepared k) w n a x = 0 :=
        orderedField_flavorVanishing _ hG _ (fun w n a x h => ih w n a x h)
      have hp : B.sourcePrefix (k+1) (e,es) n a x = 0 := by
        change (if es = [] then D.sourceR (k+1) e
          (orderedField (B.paired k) (B.sourcePrepared k) (e :: es))
          else orderedField (B.paired k) (B.sourcePrepared k) (e :: es)) n a x = 0
        split_ifs
        · exact sourceR_flavorVanishing _ _ _ _ (hU (e :: es)) n a x ha
        · exact hU (e :: es) n a x ha
      have hl : sourceLocal e (B.source (k+1) e) n a x = 0 := by
        refine sourceLocal_diagonal_flavorVanishing e _ ?_ n a x ha
        intro u v huv
        change (if u = v then _ else (0 : ℂ)) = 0
        rw [ite_eq_right huv]
      simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        sourceRGRawAdd, sourceRGRawNormalize, hp, mul_zero, zero_add]
      split_ifs
      · exact hl
      · rfl

/-- The ordered shell integration of the input gives zero readout
between distinct flavors, including on the first receiving shell. -/
theorem packet8RouteBReferencePhaseZeroTaylorRun_bilinearRead_offDiagonal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) (hij : i ≠ j) :
    (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.bilinearRead
      k e i j = 0 := by
  let G := physicalNativeShellChart A
  let B := (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive
  have hG (l m) (h : (B.paired k).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    change ((packet8RouteBReferencePhaseZeroRun A b g c V hfin).toPrimitive.paired k).value l m ≠ 0 at h
    rw [packet8RouteBReferencePhaseZeroRun_paired A b g c V hfin k,
      packet8RouteBReferenceRun_paired A g c V hfin k (hratio k)] at h
    exact sourceRGShellPairing_referenceFlavorCharge G _ l m h
  have hu := packet8RouteBReferencePhaseZeroTaylorRun_prepared_neutral_of_orderSupport
    A b g c V hfin hV hratio k
  have ha : (∑ l, referenceFlavorCharge (![jetBlackLabel i, jetWhiteLabel j] l)) ≠ 0 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hW (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      bilinear e (orderedField (B.paired k) (B.sourcePrepared k) [e])
        ![jetBlackLabel i, jetWhiteLabel j] m x = 0 :=
    orderedField_flavorVanishing _ hG _ hu [e] 2 _ _ ha
  change sourceBilinearSymbol ![jetBlackLabel i, jetWhiteLabel j]
    (bilinear e (orderedField (B.paired k) (B.sourcePrepared k) [e])
      ![jetBlackLabel i, jetWhiteLabel j]) 0 = 0
  simp only [sourceBilinearSymbol, hW, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- An equality on the single diagonal probe supplies the prescribed
local restore at the next depth. Separate flavor support handles the
other entries of the same bilinear. -/
theorem packet8RouteBReferencePhaseZeroTaylorRun_singleton_local_of_diagonalRead
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hratio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g k ≠ 0)
    (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) :
    let D := physicalNativeShellChart A
    let X := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    (i = j → X.toPrimitive.bilinearRead k e i j =
      c e.2 i * (nativeDivisor D g (k+1) * packet7C3Density D g (k+1) w)) →
    X.source (k+1) e i j = (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e i j := by
  intro D X w hDiag
  change (if i = j then c e.2 i * packet7C3Density D g (k+1) w else 0) =
    (nativeDivisor D g (k+1))⁻¹ * X.toPrimitive.bilinearRead k e i j
  by_cases h : i = j
  · have hz : nativeDivisor D g (k+1) ≠ 0 := hratio (k+1)
    rw [if_pos h, hDiag h, mul_left_comm, inv_mul_cancel_left₀ hz]
  · rw [if_neg h, packet8RouteBReferencePhaseZeroTaylorRun_bilinearRead_offDiagonal
      A b g c V hfin hV hratio k e i j h, mul_zero]

end TiltedIsing.Impl.RG.Packet3
