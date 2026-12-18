-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedAllocationRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowCumulantRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries

public section

open MeasureTheory
open scoped SchwartzMap

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At fixed connected order and fixed transfers the scalar log derivative is the signed
sum over all ordered source allocations and their incoming word tuples. -/
theorem packet9MarkedScalarOrder_hasSum_of_sectorJets
    (w : Window) (g : ℝ) (j r : ℕ) {m : ℕ}
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (X : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let c := packet7InitialRadius w.D
    let k := r+1
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    (∀ u, AnalyticAt ℂ (fun t => b.coord u (X t)) 0) →
    (∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ → ∀ u,
      HasSum (fun p : SelectedScalarInputWord => b.coord u (Q
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
          (fun t => Pi.single (σ t) 1))) →
    HasSum (fun p : Σ _ : Fin m → Fin k, Fin k → SelectedScalarInputWord =>
      (k.factorial : ℂ)⁻¹ * scalarPart (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (fun i => splitAlg (substitute
          (finiteWindowAllocatedTransferWord w U col q p.1 i (p.2 i)))))))
      (gmt20MixedDerivative (fun t => scalarPart (stepLogCoefficient C (substitute (X t)) k))) := by
  classical
  intro c k C Q b hX hReads
  let v (i : Fin m) : Fin m → ℂ := Pi.single i 1
  let L (a : Fin m → Fin k) (i : Fin k) := hmsosSampledShell_allocatedDirections a v i
  let A (a : Fin m → Fin k) (i : Fin k) :=
    ∑ u, (iteratedFDeriv ℂ (L a i).length (fun t => b.coord u (X t)) 0 (L a i).get) • b u
  have hCoord (a : Fin m → Fin k) (i : Fin k) (u : Finset (Fin (4*irDim c w.L))) :
      b.coord u (Q (A a i)) =
        iteratedFDeriv ℂ (L a i).length (fun t => b.coord u (Q (X t))) 0 (L a i).get := by
    obtain ⟨e, he, hQ⟩ := coord_receivingProjection c w.L j u
    rcases he with he | he
    · have hZero (Z) : b.coord u (Q Z) = 0 := by rw [hQ, he, zero_mul]
      simp only [hZero, iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply]
    · have hOne (Z) : b.coord u (Q Z) = b.coord u Z := by rw [hQ, he, one_mul]
      simp only [hOne, A, Module.Basis.coord_apply, Module.Basis.repr_sum_self]
  have hReadback (a : Fin m → Fin k) (i : Fin k) (u : Finset (Fin (4*irDim c w.L))) :
      HasSum (fun p : SelectedScalarInputWord =>
        b.coord u (Q (finiteWindowAllocatedTransferWord w U col q a i p)))
        (b.coord u (Q (A a i))) := by
    rw [hCoord a i u]
    exact packet9AllocatedTransfer_hasSum_of_sectorJets w j U col q X hReads a i u
  let calcRow (W : Fin k → Alg (irDim c w.L)) :=
    (k.factorial : ℂ)⁻¹ * scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (W i)))))
  let term (p : Σ _ : Fin m → Fin k, Fin k → SelectedScalarInputWord) :=
    calcRow (fun i => finiteWindowAllocatedTransferWord w U col q p.1 i (p.2 i))
  have hScalar (Z : Alg (irDim c w.L)) : scalarPart (Q Z) = scalarPart Z :=
    nativeReceivingLowModeProjection_scalarPart c w.L j Z
  have hTuple (a : Fin m → Fin k) : HasSum (fun p => term ⟨a,p⟩) (calcRow (A a)) := by
    apply HasSum.mul_left
    exact packet8_finiteWindowCumulant_hasSum_of_maskedRows w g j
      (finiteWindowAllocatedTransferWord w U col q a) (A a)
      (fun i u => (hReadback a i u).summable.norm) (hReadback a) scalarPart hScalar
  have hNorm : Summable (fun p => ‖term p‖) :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨fun a => (hTuple a).summable.norm, Summable.of_finite⟩
  rw [packet9_stepLog_mixedDerivative_eq_allocations C X scalarPart hX]
  exact (hasSum_fintype (fun a => calcRow (A a))).sigma_of_hasSum hTuple hNorm.of_norm

/-- On the actual prepared finite-window history it suffices to supply the signed
sector reads on the conserving exterior coordinates. The vanishing on the other
coordinates follows from the receiving mask, parity and the transfer character. -/
theorem packet9MarkedScalarOrder_hasSum_of_conservingSectorJets
    (w : Window) (g : ℝ) (j r : ℕ) (hj : j ≤ jointStop w) {m : ℕ}
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin m → PilotEntry w → ℂ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let k := r+1
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let amp (i : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then a i e else 0
    let X (t : Fin m → ℂ) := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g j)
      (logNormalized (packet9PilotAmplitudeHistory w g J (fun i e => t i * amp i e) j))
    (∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ → ∀ p : SelectedScalarInputWord,
      IsFiniteMeasure (U p.1.val n p.2 (col ∘ σ)).variation) →
    (∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ →
      ∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
      HasSum (fun p : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
          (fun l => Pi.single (σ l) 1))) →
    HasSum (fun p : Σ _ : Fin m → Fin k, Fin k → SelectedScalarInputWord =>
      (k.factorial : ℂ)⁻¹ * scalarPart (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (fun i => splitAlg (substitute
          (finiteWindowAllocatedTransferWord w U col q p.1 i (p.2 i)))))))
      (gmt20MixedDerivative (fun t => scalarPart (stepLogCoefficient C (substitute (X t)) k))) := by
  intro c T k C Q b amp X hFinite hRead
  have hV := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj
  have hVac := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj
  have hPrepared := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hV hVac
  let L : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ({ toFun := fun t i e => t i * amp i e
       map_add' := by intro t t'; ext i e; exact add_mul _ _ _
       map_smul' := by intro z t; ext i e; exact mul_assoc _ _ _ } :
      (Fin m → ℂ) →ₗ[ℂ] (Fin m → PilotEntry w → ℂ)).toContinuousLinearMap
  apply packet9MarkedScalarOrder_hasSum_of_sectorJets w g j r U col q X
  · intro u
    have hAnalytic u := hPrepared u
    exact ((map_zero L).symm ▸ hAnalytic u).comp (L.analyticAt 0)
  · intro n σ hσ
    letI (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val n p.2 (col ∘ σ)).variation :=
      hFinite n σ hσ p
    exact finiteWindow_preparedTransferWord_hasSum_of_conserving w g J a q σ j hj hreg hModes
      (fun p : SelectedScalarInputWord => p.1.val) (fun p => p.1.property.1)
      (fun p => p.1.property.2) (fun p => Prod.fst ∘ p.2) (fun p => selectedPlaneDirections ∘ p.2)
      (fun p => U p.1.val n p.2 (col ∘ σ)) (hRead n σ hσ)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
