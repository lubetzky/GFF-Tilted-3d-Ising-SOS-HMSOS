-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLeafSymbol
import TiltedIsing.Impl.Reference.PlaneLeafBound

/-! # Summing the plane scalar matching over all incoming jet labels -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- At fixed slot allocation and matched chiralities, the finite
sum of jet-labelled scalar readouts places the sum over the
incoming jet labels inside each leaf of the single loop integral. -/
theorem packet9RouteB_planeScalarMatching_sumJets
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i)) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (slot : Fin m → Σ i, Fin (src i))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (U : ∀ v, (Fin (f v) → JetMultiIndex) →
      VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v δ, IsFiniteMeasure (U v δ).variation]
    (dirs : ∀ v, (Fin (f v) → JetMultiIndex) → Fin (f v) → List (Fin 2)) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let P := packet7C3Parameters D
    let p := G.routeMomenta (retainedCharge (retainedVertex pick slot) κ)
    let μ k v := planeLegMomentum pick slot σ (p k) κ v
    let line k e := P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ e) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (p k e)))
    (∑ δ : (v : Fin (r+1)) → Fin (f v) → JetMultiIndex,
      planeRoutedReadoutTerm D g j A pick root χ ψ (fun v => dirs v (δ v)) slot
        (fun v => U v (δ v)) κ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r+1) // v ≠ root} *
          ((((P.sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
            ∫ k, (∏ e, line k e) *
              ∏ v, ∑ δ : Fin (f v) → JetMultiIndex,
                planeLeafSymbolTerm P (planeHalf_pos D) (U v δ) (dirs v δ) (μ k v)
                ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))) := by
  intro G P p μ line
  let K := {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let ν : Measure K := Measure.pi fun _ => volume
  let J := (v : Fin (r+1)) → Fin (f v) → JetMultiIndex
  let Q (δ : J) (k : K) :=
    (∏ e, line k e) *
      ∏ v, planeLeafSymbolTerm P (planeHalf_pos D) (U v (δ v)) (dirs v (δ v)) (μ k v)
  let c : ℂ := (((P.sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q)
  have hc₀ : c ≠ 0 := by
    apply pow_ne_zero
    apply div_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 P.discriminant_pos).ne'
    · exact Complex.ofReal_ne_zero.mpr (planeHalf_pos D).ne'
  have hCont (v : Fin (r+1)) : Continuous (fun k : K => μ k v) := by
    apply continuous_pi
    intro l
    rcases l with l | l
    · dsimp only [μ, planeLegMomentum]
      rcases h : pick.symm ⟨v,l⟩ with b | (w | t)
      · simp only [h, Sum.elim_inl]
        exact continuous_routeMomenta G _ (σ.symm b)
      · simp only [h, Sum.elim_inr, Sum.elim_inl]
        exact (continuous_routeMomenta G _ w).neg
      · simp only [h, Sum.elim_inr]
        exact continuous_const
    · exact continuous_const
  have hIntegrable (δ : J) : Integrable (Q δ) ν := by
    let spec (e : Fin q) := planeWickSpectrum D g j (χ (σ e))
      (planeBlackDirs pick (fun v => dirs v (δ v)) (σ e))
      (planeWhiteDirs pick (fun v => dirs v (δ v)) e)
    have hLine := integrable_routed_prod G (retainedCharge (retainedVertex pick slot) κ) spec
      (fun _ => continuous_planeWickSpectrum D g j hz _ _ _)
      (fun _ => bounded_planeWickSpectrum D g j hz _ _ _)
      (fun _ => integrable_planeWickSpectrum D g j hz _ _ _)
    have hLeaf : Continuous (fun k : K => ∏ v, planeLeafReadout P (planeHalf_pos D) (U v (δ v)) (μ k v)) :=
      continuous_finsetProd _ fun v _ => (continuous_planeLeafReadout P _ (U v (δ v))).comp (hCont v)
    have hProd : Integrable (fun k : K => (∏ e, spec e (p k e)) *
        ∏ v, planeLeafReadout P (planeHalf_pos D) (U v (δ v)) (μ k v)) ν := by
      apply hLine.mul_bdd hLeaf.aestronglyMeasurable
        (c := ∏ v, (U v (δ v)).variation.real Set.univ)
      exact Filter.Eventually.of_forall fun k => by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
          norm_planeLeafReadout_le P _ (U v (δ v)) (μ k v)
    refine (hProd.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun k => ?_)
    have h := routed_integrand_eq_leafSymbols D g j pick slot χ (fun v => dirs v (δ v)) σ
      (p k) κ (fun v => U v (δ v))
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_assoc] at h
    change _ = c * Q δ k at h
    calc
      _ = c⁻¹ * (c * Q δ k) := congrArg (c⁻¹ * ·) h
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hc₀, one_mul]
  have hTerm (δ : J) := planeRoutedReadoutTerm_mul_retained_eq D g j A pick root χ ψ
    (fun v => dirs v (δ v)) slot (fun v => U v (δ v)) κ σ hc hm
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hTerm
  simp_rw [hTerm, ← Finset.mul_sum]
  rw [← integral_finset_sum _ (fun δ _ => hIntegrable δ)]
  congr 3
  apply integral_congr_ae
  filter_upwards with k
  change (∑ δ : J, Q δ k) = _
  simp only [Q, ← Finset.mul_sum]
  rw [Fintype.prod_sum]

end TiltedIsing.Impl.Reference.Packet7R1
