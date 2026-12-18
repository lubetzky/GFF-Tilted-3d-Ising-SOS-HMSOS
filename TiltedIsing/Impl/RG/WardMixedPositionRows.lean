-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNativeMixedAssembly
public import TiltedIsing.Impl.RG.WardTwoRootMaskedTuple
import TiltedIsing.Impl.RG.WardRootedCarryReadout
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Realize the native mixed shell by signed position rows with two
prescribed source addresses and Haar restoration on the ordinary slots. -/
theorem rootedWardMixed_of_positionRows
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) (hL : 0 < L)
    (hT : 0 < (packet7InitialRadius D / 2)*L) [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x y : Field D L) (hx : parityMap _ x = x) (hy : parityMap _ y = y)
    (p s : ℝ≥0∞) (hp : p < ⊤) (hW : nativeReceivingVacuum D (g : ℂ) L j ≠ 0)
    {I : (n : ℕ) → Fin (n+2) → Type} [∀ n i, Countable (I n i)]
    (f src : ∀ n i, I n i → ℕ)
    (hf : ∀ n i l, Even (f n i l))
    (β : ∀ n i l, Fin (f n i l) → Bool × Bool)
    (dirs : ∀ n i l, Fin (f n i l) → List (Fin 2))
    (hDirs : ∀ n i l k, (dirs n i l k).length ≤ 2)
    (U : ∀ n i l, VectorMeasure (Slots (f n i l) (src n i l)) ℂ)
    [∀ n i l, IsFiniteMeasure (U n i l).variation]
    (keep : ∀ n (k : (i : Fin (n+2)) → I n i), Fin 2 → Σ i, Fin (src n i (k i))) :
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
    let scale (n : ℕ) (i : Fin (n+2)) : ℂ := if i.val < 2 then ζ else 1
    let X (n : ℕ) := Fin.cons (α := fun _ => Field D L) (rescaleEven ζ x)
      (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ y) (fun _ : Fin n => O))
    let W (n : ℕ) (i : Fin (n+2)) (l : I n i) := rootedJetWord D L (β n i l) (dirs n i l)
      (if i.val < 2 then U n i l else referenceUV_restoreCoefficient T (U n i l))
    let rows n i l := rescaleEven (scale n i) (W n i l)
    let J (n : ℕ) (k : ∀ i, I n i) := NativePositionRetainedSubset
      (fun i => f n i (k i)) (fun i => β n i (k i))
    let ν (n : ℕ) (k : ∀ i, I n i) (l : J n k) :=
      wardTwoRootSubsetCoefficient D (g : ℂ) j L l (fun i => dirs n i (k i))
        (keep n k) (fun i => U n i (k i)) (scale n)
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    scalarPart (substitute O) = 0 →
    Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) k‖) →
    (∀ n i u, Summable (fun k => ‖b.coord u (Q (rows n i k))‖)) →
    (∀ n i u, HasSum (fun k => b.coord u (Q (rows n i k))) (b.coord u (Q (X n i)))) →
    (∀ n k l, IsFiniteMeasure (ν n k l).variation) →
    (∑' n, ∑' k, ∑' l : J n k,
      rootedJetMass T κ ρ R (l.directions (fun i => dirs n i (k i))) (ν n k l)) ≤ p →
    (∑' n, ∑' k : (i : Fin (n+2)) → I n i,
      ‖((n.factorial : ℂ)⁻¹ * ∏ i, (scale n i)^(f n i (k i)/2)) *
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (W n i (k i))))))‖ₑ) ≤ s →
    RootedWardRepresented D L hT κ ρ (j+1) (advance D g L j x y 0) p ∧
      ‖scalarPart (read D g L false j x y 0)‖ₑ ≤ s := by
  classical
  intro c T R Q b P O C ζ scale X W rows J ν hO hLog hs hRows hFin hMass hScalar
  let V (l : Σ n, Σ k, J n k) : RootedWardWord :=
    ⟨l.2.2.degree, 2, l.2.2.degree_pos, l.2.2.degree_even, by norm_num, l.2.2.colors,
      l.2.2.directions (fun i => dirs l.1 i (l.2.1 i)), (fun i => by
        let a := l.2.2.pick (.inr (.inr i))
        exact hDirs l.1 a.1 (l.2.1 a.1) a.2), ν l.1 l.2.1 l.2.2, hFin l.1 l.2.1 l.2.2⟩
  haveI (n : ℕ) : Countable (Σ k, J n k) := by dsimp only [J]; infer_instance
  refine rootedWardMixed_of_nativeSlotRows D g L j hT κ ρ hκ hρ x y hx hy p s hp hW
    (K := J) rows V hO hLog hs hRows ?_ ?_ ?_
  · rw [ENNReal.tsum_sigma']
    exact (ENNReal.tsum_le_tsum fun n => by rw [ENNReal.tsum_sigma']).trans hMass
  · intro n k u hu
    let coord := b.coord u
    let z (l : J n k) := rootedJetWord D L l.colors (l.directions (fun i => dirs n i (k i))) (ν n k l)
    let val := (n.factorial : ℂ)⁻¹ * coord (Q (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun i => splitAlg (substitute (rows n i (k i)))))))
    change (∑' l : J n k, coord (Q (z l))) = val
    have h : (∑ l : J n k, coord (Q (z l))) = val :=
      wardTwoRootTuple_coord_masked_rescale D (g : ℂ) j hL
        (n := n) (m := 2) (f := fun i => f n i (k i)) (src := fun i => src n i (k i))
        (fun i => hf n i (k i)) (fun i => β n i (k i)) (fun i => dirs n i (k i))
        (keep n k) (fun i => U n i (k i)) (scale n) u hu.ne_empty
    rw [tsum_fintype]
    exact h
  · refine (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun k => ?_).trans hScalar
    as_aux_lemma =>
      have hQ (z : Field D L) : scalarPart (Q z) = scalarPart z := by
        simpa only [Q, nativeReceivingLowModeProjection_eq] using
          (scalarPart_torus (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) z)
      let F := centeredCumulantTest (Matrix.diagonal C) (n := n+2) scalarPart
      let price (i : Fin (n+2)) := scale n i ^ (f n i (k i)/2)
      have hScale (i : Fin (n+2)) : rows n i (k i) = price i • W n i (k i) := by
        let V := if i.val < 2 then U n i (k i) else referenceUV_restoreCoefficient T (U n i (k i))
        haveI : IsFiniteMeasure V.variation := by
          by_cases hi : i.val < 2
          · simpa only [V, hi, ite_true] using (inferInstance : IsFiniteMeasure (U n i (k i)).variation)
          · simpa only [V, hi, ite_false] using
              isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U n i (k i)))
        change rescaleEven (scale n i) (rootedJetWord D L (β n i (k i)) (dirs n i (k i)) V) =
          price i • rootedJetWord D L (β n i (k i)) (dirs n i (k i)) V
        rw [rootedJetWord_rescaleEven, rootedJetWord_complex_smul]
      change ‖(n.factorial : ℂ)⁻¹ * scalarPart (Q (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (fun i => splitAlg (substitute (rows n i (k i)))))))‖ₑ ≤ _
      rw [hQ]
      simp_rw [hScale]
      have hF := F.map_smul_univ price (fun i => W n i (k i))
      simp only [F, centeredCumulantTest_apply, smul_eq_mul] at hF
      rw [hF, ← mul_assoc]

end TiltedIsing.Impl.RG.Weak51.WardMerger
