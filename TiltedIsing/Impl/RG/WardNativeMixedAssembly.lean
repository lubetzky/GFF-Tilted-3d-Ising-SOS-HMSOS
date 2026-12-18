-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMixedShellAssembly
public import TiltedIsing.Impl.RG.WardMixedFromRows
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Analysis.Normed.Group.InfiniteSum

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The mixed shell uses the actual native divisor and vacuum log.
Each signed tuple yields its positive outgoing rows and its scalar
cumulant. Their summed budgets control the two parts of the shell. -/
theorem rootedWardMixed_of_nativeSlotRows
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x y : Field D L) (hx : parityMap _ x = x) (hy : parityMap _ y = y)
    (p s : ℝ≥0∞) (hp : p < ⊤) (hW : nativeReceivingVacuum D (g : ℂ) L j ≠ 0)
    {I : (n : ℕ) → Fin (n+2) → Type}
    {K : (n : ℕ) → ((i : Fin (n+2)) → I n i) → Type}
    [∀ n, Countable (Σ k, K n k)]
    (rows : ∀ n i, I n i → Field D L)
    (U : (Σ n, Σ k, K n k) → RootedWardWord) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let P := packet7C3Parameters D
    let O := gmt20NativeShellInput P c L (nativeStepRatio D (g : ℂ) j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian (g : ℂ) j L)
    let C := nativeReceivingCovariance D (g : ℂ) L j
    let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
    let X (n : ℕ) := Fin.cons (α := fun _ => Field D L) (rescaleEven ζ x)
      (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ y) (fun _ : Fin n => O))
    let v (n : ℕ) (k : ∀ i, I n i) u := (n.factorial : ℂ)⁻¹ *
      b.coord u (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (rows n i (k i)))))))
    let Z (l : Σ n, Σ k, K n k) := rootedJetWord D L (U l).colors (U l).directions (U l).coefficient
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    scalarPart (substitute O) = 0 →
    Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) k‖) →
    (∀ n i u, Summable (fun k => ‖b.coord u (Q (rows n i k))‖)) →
    (∀ n i u, HasSum (fun k => b.coord u (Q (rows n i k))) (b.coord u (Q (X n i)))) →
    (∑' l, rootedJetMass T κ ρ R (U l).directions (U l).coefficient) ≤ p →
    (∀ n k u, u.Nonempty → (∑' l : K n k, b.coord u (Q (Z ⟨n,k,l⟩))) = v n k u) →
    (∑' n, ∑' k, ‖v n k ∅‖ₑ) ≤ s →
    RootedWardRepresented D L hT κ ρ (j+1) (advance D g L j x y 0) p ∧
      ‖scalarPart (read D g L false j x y 0)‖ₑ ≤ s := by
  intro c T R Q b P O C ζ X v Z hO hLog hSumm hRows hMass hPos hScalar
  apply rootedWardMixed_of_signed_rows D g L j hT κ ρ hκ hρ x y p s hp
    (I := fun n => Σ k, K n k) U (fun n u => ∑' k, v n k u) hMass
  · intro n u hu
    as_aux_lemma =>
      have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      let f (l : Σ k, K n k) := b.coord u (Q (Z ⟨n,l⟩))
      have h : Summable f :=
        (wardRootedProjected_summable D L j κ ρ R hκ hρ hR u U (hMass.trans_lt hp)).sigma_factor n
      change (∑' l, f l) = ∑' k, v n k u
      rw [h.tsum_sigma' (fun k => h.sigma_factor k)]
      exact tsum_congr (fun k => hPos n k u hu)
  · intro u
    as_aux_lemma =>
      have h := wardFreshCore_masked_hasSum_of_slotRows D (g : ℂ) L j O (rescaleEven ζ x)
        (rescaleEven ζ y) I rows u hO (parityMap_split_nativeReceivingExponent D (g : ℂ) L j)
        (parityMap_split_substitute_rescaleEven ζ hx) (parityMap_split_substitute_rescaleEven ζ hy)
        hW hLog hSumm hRows
      have hRead : freshCore C O (rescaleEven ζ x) (rescaleEven ζ y) = read D g L false j x y 0 := by
        rw [freshCore_apply]
        simp only [read, Bool.false_eq_true, ite_false, packet7C3WardAbsorbedWeight, map_zero]
        rfl
      change HasSum _ (b.coord u (Q (freshCore C O (rescaleEven ζ x) (rescaleEven ζ y)))) at h
      rw [hRead] at h
      refine h.congr_fun fun n => ?_
      exact tsum_mul_left
  · exact (ENNReal.tsum_le_tsum fun _ => enorm_tsum_le_tsum_enorm).trans hScalar

end TiltedIsing.Impl.RG.Weak51.WardMerger
