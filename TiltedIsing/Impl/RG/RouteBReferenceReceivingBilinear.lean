-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedNeutral
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsLocalization

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.RouteBReferenceOrientedAlternation
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected

/-! # The restored singleton symbol on the receiving band -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

private theorem sourceLocal_bilinear_symbol (e : CoefficientRgEdge) (c : Fin 2 → Fin 2 → ℂ)
    (i t : Fin 2) (q : Fin 2 → ℝ × ℝ) :
    let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel t]
    sourceBilinearSymbol a (bilinear e (sourceLocal e c) a) q = c i t := by
  classical
  intro a
  let m₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  have h (m : Fin 2 → JetMultiIndex) (hm : m ≠ m₀) (x : Fin 2 → Pt) :
      bilinear e (sourceLocal e c) a m x = 0 :=
    item5_sourceLocal_eq_zero_of_unsupported e c _ _ (fun hp => hm hp.1)
  unfold sourceBilinearSymbol
  rw [Finset.sum_eq_single m₀]
  · simp only [bilinear, m₀, item5_sourceLocal_coefficient, a]
    rw [tsum_eq_single (0 : Fin 2 → Pt)]
    · simp [jetSymbolPhase, jetWordMultiplier, rgIntegerDisplacement, momentumPairing]
    · intro x hx
      simp [hx]
  · intro m _ hm
    simp only [h m hm, zero_mul, tsum_zero]
  · simp

private theorem sourceBilinearSymbol_normalize_addLocal
    (e : CoefficientRgEdge) (K : Raw) (c : Fin 2 → Fin 2 → ℂ) (ζ : ℂ)
    (i t : Fin 2) (q : Fin 2 → ℝ × ℝ) :
    let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel t]
    (∀ m, Summable (fun x => ‖bilinear e K a m x‖)) →
    sourceBilinearSymbol a (bilinear e
        (sourceRGRawAdd (sourceRGRawNormalize ζ K) (sourceLocal e c)) a) q =
      ζ⁻¹ * sourceBilinearSymbol a (bilinear e K a) q + c i t := by
  intro a hK
  rw [← sourceLocal_bilinear_symbol e c i t q]
  simp only [sourceBilinearSymbol, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  let f (x : Fin 2 → Pt) := bilinear e K a m x * jetSymbolPhase a q x
  let l (x : Fin 2 → Pt) := bilinear e (sourceLocal e c) a m x * jetSymbolPhase a q x
  have hf : Summable f := by
    apply Summable.of_norm
    simpa only [f, norm_mul, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal, mul_one] using hK m
  have hl : Summable l := by
    apply ((hasSum_ite_eq (0 : Fin 2 → Pt) (l 0)).congr_fun ?_).summable
    intro x
    by_cases hx : x = 0
    · subst x
      simp
    · rw [ite_eq_right hx]
      have hLocal : bilinear e (sourceLocal e c) a m x = 0 := by
        apply item5_sourceLocal_eq_zero_of_unsupported
        intro hp
        apply hx
        funext y
        exact add_right_cancel (show x y + anchor e = 0 + anchor e by
          simpa only [zero_add] using congrFun hp.2 y)
      simp [l, hLocal]
  simp only [bilinear, sourceRGRawAdd, sourceRGRawNormalize, show 2 / 2 = 1 by decide, pow_one]
  change (∑' x, (ζ⁻¹ * bilinear e K a m x +
        bilinear e (sourceLocal e c) a m x) * jetSymbolPhase a q x) * _ =
      ζ⁻¹ * ((∑' x, f x) * _) + (∑' x, l x) * _
  simp only [add_mul, mul_assoc]
  change (∑' x, (ζ⁻¹ * f x + l x)) * _ = ζ⁻¹ * ((∑' x, f x) * _) + (∑' x, l x) * _
  rw [(hf.mul_left ζ⁻¹).tsum_add hl, tsum_mul_left]
  ring

/-- On the band the singleton preparation equals the normalized
predecessor symbol plus the difference between the prescribed injection
and the generated local coefficient. -/
theorem Item5PrimitivePrefix.sourcePrepared_succ_symbol_of_bilinearMass
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (X : Item5PrimitivePrefix (physicalKernelChart A false)) (j : ℕ)
        (e : CoefficientRgEdge) (i t : Fin 2) (q : Fin 2 → ℝ × ℝ),
        let K := orderedField (X.paired j) (X.sourcePrepared j) [e]
        let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel t]
        let ζ := 1 + (X.history (j+1)).2
        (∀ n β x (π : Equiv.Perm (Fin n)),
          K n (β ∘ π) (x ∘ π) = (π.sign : ℂ) * K n β x) →
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
        (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
        sourceBilinearSymbol a (bilinear e (X.sourcePrepared (j+1) [e]) a) q =
          ζ⁻¹ * (sourceBilinearSymbol a (bilinear e K a) q - X.bilinearRead j e i t) +
            X.source (j+1) e i t := by
  classical
  intro D
  obtain ⟨κ₀, hκ₀, hSpec⟩ := sourceBilinearF54Remainder_spec D
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκc X j e i t q K a ζ hAlt hMass hq
  obtain ⟨C, _, hTrim⟩ := hSpec κ hκ hκc
  let R := (physicalKernelChart A false).sourceR (j+1) e K
  have hB : bilinear e R = sourceBilinearF54Remainder D (j+1) (bilinear e K) :=
    (physicalKernelChart A false).sourceGraph D rfl rfl j e K
  have hKAlt (α m x) (π : Equiv.Perm (Fin 2)) :
      bilinear e K (α ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * bilinear e K α m x :=
    hAlt 2 (fun k => (α k, m k)) (fun k => x k + anchor e) π
  obtain ⟨hsymbol, hcap⟩ := hTrim j 1 le_rfl Loc.taylor (bilinear e K) hKAlt hMass
  rw [← hB] at hsymbol hcap
  have hcross : (a 0).val % 2 ≠ (a 1).val % 2 := by
    fin_cases i <;> fin_cases t <;> decide
  have hR : sourceBilinearMass κ (infraredScale D.shell (j+1)) (bilinear e R) < ⊤ :=
    hcap.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass)
  have hsector : sectorMass κ (infraredScale D.shell (j+1)) (bilinear e R a) < ⊤ := by
    rw [sourceBilinearMass_eq_sum] at hR
    exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt hR
  have hScale : 0 < infraredScale D.shell (j+1) :=
    div_pos D.shell.dStar.property (by positivity)
  have hsum (m : Fin 2 → JetMultiIndex) :
      Summable (fun x => ‖bilinear e R a m x‖) :=
    sector_summable hScale hκ.le _ hsector m
  change sourceBilinearSymbol a
    (bilinear e (sourceRGRawAdd (sourceRGRawNormalize ζ R)
      (sourceLocal e (X.source (j+1) e))) a) q = _
  rw [sourceBilinearSymbol_normalize_addLocal e R _ ζ i t q hsum, hsymbol a hcross q hq]
  simp only [Loc.remainder, Loc.project_source_bilinear _ _ hcross]
  rfl

/-- The previous diagonal comparison restores the entire normalized
two-field predecessor symbol on the next band. Flavor neutrality handles
the other matrix entries of the same singleton. -/
theorem routeBOrientedTaylorRun_sourcePrepared_succ_symbol_of_diagonalRead_and_mass
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
        (j : ℕ) (e : CoefficientRgEdge) (i t : Fin 2) (q : Fin 2 → ℝ × ℝ),
        let X := routeBOrientedTaylorRun A b g c V hfin
        let K := orderedField (X.toPrimitive.paired j) (X.toPrimitive.sourcePrepared j) [e]
        let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel t]
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ r, V f m hf χ α r = 0) →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        (i = t → X.toPrimitive.bilinearRead j e i t = c e.2 i *
          (nativeDivisor D g (j+1) *
            packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))) →
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
        (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
        sourceBilinearSymbol a (bilinear e (X.toPrimitive.sourcePrepared (j+1) [e]) a) q =
          (1 + (X.history (j+1)).2)⁻¹ * sourceBilinearSymbol a (bilinear e K a) q := by
  intro D
  obtain ⟨κ₀, hκ₀, hSymbol⟩ := Item5PrimitivePrefix.sourcePrepared_succ_symbol_of_bilinearMass A
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκ₀' b g c V hfin j e i t q X K a hV hratio hdiag hmass hq
  have hstep := hSymbol κ hκ hκ₀' X.toPrimitive j e i t q
    (routeBOrientedTaylorRun_singleton_orderedField_comp A b g c V hfin e j) hmass hq
  have hrestore := routeBOrientedTaylorRun_singleton_local_of_diagonalRead
    A b g c V hfin hV hratio j e i t hdiag
  change X.toPrimitive.source (j+1) e i t =
    (1 + (X.toPrimitive.history (j+1)).2)⁻¹ * X.toPrimitive.bilinearRead j e i t at hrestore
  rw [hstep, hrestore, mul_sub, sub_add_cancel]
  rfl

end TiltedIsing.Impl.RG.Packet3
