-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularPlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularSuccessor
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalance
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion
import TiltedIsing.Impl.Transfer.LastModeMovingSampledTerminal
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.RG.CoefficientRgReferenceVacuumContraction
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularComparison
import Mathlib.Tactic

/-! # From a one-shell winding defect to the native regular vacuum prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped InnerProductSpace

noncomputable section

/-- The outgoing field map acts on the kinetic jet with the single
quadratic divisor, including when a selected dispersion vanishes. -/
theorem physicalT3_nativeRegularKinetic_map
    {d : ℕ} (a : Fin d → ℂ) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) :
    ExteriorAlgebra.map (t • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (bilinearForm d (Matrix.diagonal a)) =
      bilinearForm d (Matrix.diagonal fun i => a i / ζ) := by
  classical
  have hDiag (b : Fin d → ℂ) : bilinearForm d (Matrix.diagonal b) = ∑ i, b i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [hDiag, hDiag, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pair, psiB, psiW, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply,
    LinearMap.id_apply, smul_mul_smul, smul_smul, ← pow_two t, ht, div_eq_mul_inv]

/-- The native shell prefix has balanced representatives on the
receiving norm ball once the UV seed and a one-shell winding estimate
are available. Its scalar increments are the actual formal vacuum
orders. The restart uses the exact kinetic subtraction of the same
planar input in the already-normalized receiving units. -/
theorem physicalT3_nativeRegularWinding_of_uvSeed_and_shellDefect
    (lo c c' κ ρ cGram Λ M B : ℝ)
    (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hGram : 0 < cGram) (hΛ : 0 < Λ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C E ε : ℝ, 0 < C ∧ 0 ≤ E ∧ 0 < ε ∧
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3ReferenceHistory A V u →
    ∀ (UV : Algebra G.modes), GrassmannEven UV →
    ∀ uv : ℂ, grassmannScalarPart G.modes UV = Complex.exp uv →
    ∀ (J : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let S := PhysicalT2BulkHistory.input A V
    let N := PhysicalT2BulkHistory.normalized A V
    let z j := KernelChart.z (u (j+1)).1
    let ζ j := 1 + z j
    let τ := G.flavorTwist D
    let g := PhysicalT2BulkHistory.shells A V
    let Jpair j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
    let P j := ExteriorAlgebra.map (G.projection D j)
    let order j U := finiteVolumeBBFGridOrderChart Γ G.modes τ (g j) κ ρ (s j) cGram hρ (hs j) (ζ j) U
    (∀ j ≤ J, lo ≤ (T.scale : ℝ) * s j) →
    (∀ j < J, ζ j ≠ 0) →
    (∀ j < J, (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1) →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (L R : ℕ → JetLeg × ((ℤ × ℤ) ⧸ Γ) → H),
    (∀ j < J, ∀ l m, Jpair j l m = ⟪L j l, R j m⟫_ℂ) →
    (∀ j < J, ∀ l, ‖L j l‖ ≤ 1) → (∀ j < J, ∀ m, ‖R j m‖ ≤ 1) →
    (∀ j < J, ∀ l m, (∑' x, ‖Jpair j (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ (s j) x) ≤ Λ / (s j) ^ 2) →
    ∀ (hS : ∀ j, (S j).FiniteAt κ ρ (s j)) (hN : ∀ j < J, (N (j+1)).FiniteAt κ ρ (s (j+1))),
    let sample j := G.periodize D hκ.le hρ j (S j) (hS j)
    let raw j := if hj : j < J then G.periodize D hκ.le hρ (j+1) (N (j+1)) (hN j hj) else 0
    ∀ (hτ : ∀ w x, ‖τ w x‖ = 1) (U₀ : FiniteVolumeJetChart Γ),
    WitnessGridChartBalanced U₀ →
    P 0 (physicalT3NativeRegularPrepared G A u UV 0) = P 0 (G.read D κ ρ 0 U₀) →
    (∀ j ≤ J, ‖sample j‖ ≤ M * δ) →
    ‖U₀ - sample 0‖ ≤ B * δ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s 0)) →
    (∀ j < J, ‖witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
      (∑' r, order j (sample j) r) - raw j‖ ≤
        B * δ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s (j+1)))) →
    ∃ U : ℕ → FiniteVolumeJetChart Γ,
      (∀ j ≤ J, WitnessGridChartBalanced (U j) ∧
        ‖U j - sample j‖ ≤ E * δ * Real.exp (-c' * Real.sqrt ((T.scale : ℝ) * s j)) ∧
        P j (physicalT3NativeRegularPrepared G A u UV j) = P j (G.read D κ ρ j (U j)) ∧
        grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) =
          Complex.exp (uv + ∑ k ∈ Finset.range j, ∑' r, physicalT3NativeRegularVacuumOrder G A u UV k r)) ∧
      ‖U J‖ ≤ C * δ ∧
      (∀ j < J, ‖U j‖ ≤ C * δ ∧
        Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) := by
  obtain ⟨C, E, ε, hC, hE, hε, hEstimate⟩ :=
    lastMode_sampledTerminalChart_le_of_shellComparison lo c c' κ cGram Λ M B
      hlo hc' hcc' hκ.le hGram hΛ hM hB
  refine ⟨C, E, min ε (Λ * C)⁻¹, hC, hE,
    lt_min hε (inv_pos.mpr (mul_pos hΛ hC)), ?_⟩
  intro T G A V u hHist UV hEven uv hUV J δ hδ hδε D Γ s hs S N z ζ τ g Jpair P order
    hStop hζ hReserve H _ _ L R hPair hL hR hLine hS hN sample raw hτ U₀ hBal₀ hRead₀ hSample hInit hDefect
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let U := lastModeSampledChartHistory Γ G.modes τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ
    (fun _ => 0) (fun j => sample (j+1) - raw j) U₀
  have hEst := hEstimate Γ D.shell 0 (T.scale : ℝ) G.modes τ hτ g ρ hρ ζ
    (fun _ => 0) sample raw U₀ J δ hδ (hδε.trans (min_le_left _ _))
  simp only [Nat.zero_add, add_zero] at hEst
  obtain ⟨hTerm, hClose, hOrders⟩ := hEst hStop hζ hReserve H L R hPair hL hR hLine
    (fun j hj => hSample j hj.le) (hSample J le_rfl) hInit hDefect
  change ‖U J‖ ≤ C * δ at hTerm
  change ∀ j ≤ J, ‖U j - sample j‖ ≤ _ at hClose
  change ∀ j < J, ‖U j‖ ≤ C * δ ∧ Summable (fun r => ‖order j (U j) r‖) at hOrders
  let out j := ∑' r, order j (U j) r
  let alt j := witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
  have hSucc (j : ℕ) : U (j+1) = alt j (out j) + (sample (j+1) - raw j) := by
    simp only [U, lastModeSampledChartHistory, add_zero, out, alt, order]
  have hPeriodBal (j : ℕ) (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ (s j)) :
      WitnessGridChartBalanced (G.periodize D hκ.le hρ j K hK) :=
    witnessGridChart_periodizedChart_balanced K Γ
      (fun _ a i => finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1)
      (fun _ a i x => finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (a i.succ).1 x)
      κ ρ (s j) hκ.le hρ (hs j) hK
  have hBalOut (j : ℕ) (hBalU : WitnessGridChartBalanced (U j)) :
      WitnessGridChartBalanced (out j) :=
    FiniteVolumeJetChart.balanced_tsum _ (fun r =>
      finiteVolumeBBFGridOrderChart_balanced Γ G.modes τ (g j) κ ρ (s j) cGram hρ (hs j) (ζ j)
        (U j) hBalU r)
  have hRaw (j : ℕ) (hj : j < J) :
      raw j = G.periodize D hκ.le hρ (j+1) (N (j+1)) (hN j hj) := dite_eq_left hj
  have hBal : ∀ j ≤ J, WitnessGridChartBalanced (U j) := by
    intro j hj
    induction j with
    | zero => exact hBal₀
    | succ j ih =>
      have ho := hBalOut j (ih (Nat.le_of_succ_le hj))
      have hShift : WitnessGridChartBalanced (sample (j+1) - raw j) := by
        intro n a ha x
        have hb := hPeriodBal (j+1) (S (j+1)) (hS (j+1)) n a ha x
        change sample (j+1) ⟨n,a,x⟩ = 0 at hb
        rw [hRaw j (Nat.lt_of_succ_le hj)]
        simp only [lp.coeFn_sub, Pi.sub_apply, hb,
          hPeriodBal (j+1) _ (hN j (Nat.lt_of_succ_le hj)) n a ha x, sub_self]
      rw [hSucc]
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s j / 2) hρ
        (half_pos (hs j)) (out j) ho).add hShift
  let read j := G.read D κ ρ j
  let vac j r := grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
    (finiteVolumeBBFGridCovariance Γ τ G.grid (g j)) LinearMap.id (read j (U j)) r)
  have hVac (j : ℕ) (hj : j < J) : Summable (fun r => ‖vac j r‖) := by
    have hDegree : 4 * (Real.sqrt cGram / ρ) ≤ 1 := by
      have hfirst : 0 ≤ (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) := by positivity
      have hsecond : 0 ≤ Real.sqrt cGram / ρ := by positivity
      have hb := hReserve j hj
      linarith only [hb, hfirst, hsecond]
    have hSmall : Λ * (C * δ) ≤ 1 := by
      have he := (le_div_iff₀ (mul_pos hΛ hC)).mp
        (show δ ≤ 1 / (Λ * C) from by simpa only [one_div] using hδε.trans (min_le_right _ _))
      rw [← mul_assoc, mul_comm (Λ * C) δ]
      exact he
    exact coefficientRgReferenceGridVacuum_summable_of_reservedShell Γ D.shell.p θ hθ
      (g j) G.grid (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm κ ρ (s j) cGram Λ
      hκ.le hρ (hs j) hGram hΛ.le hDegree LinearMap.id (U j) (hBal j hj.le)
      ((mul_le_mul_of_nonneg_left (hOrders j hj).1 hΛ.le).trans hSmall)
      hτ (L j) (R j) (hPair j hj) (hL j hj) (hR j hj) (hLine j hj)
  let F j := physicalT3RegularMoment G A u UV j
  let vacNative j := ∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r
  have hPrefix : ∀ j ≤ J, P j (physicalT3NativeRegularPrepared G A u UV j) = P j (read j (U j)) ∧
      grassmannScalarPart G.modes (F j) = Complex.exp (uv + ∑ k ∈ Finset.range j, vacNative k) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨hRead₀, by simpa only [F, physicalT3RegularMoment, Finset.range_zero, Finset.sum_empty,
        add_zero] using hUV⟩
    | succ j ih =>
      have hj' : j < J := hj
      obtain ⟨hRead, hScalar⟩ := ih hj'.le
      have ha : grassmannScalarPart G.modes (F j) ≠ 0 := hScalar.symm ▸ Complex.exp_ne_zero _
      let t := ζ j ^ (-(1/2 : ℂ))
      have ht : t ^ 2 = (ζ j)⁻¹ := by
        dsimp only [t]
        rw [← Complex.cpow_mul_nat, show -(1/2 : ℂ) * ((2 : ℕ) : ℂ) = -1 by norm_num,
          Complex.cpow_neg_one]
      obtain ⟨_, hA, _, _, hConnected⟩ :=
        physicalT3_nativeRegularMoment_succ_of_normalizedChartOrders G hHist UV hEven κ ρ cGram
          hρ hGram j (ζ j) t ht (U j) (hBal j hj'.le) ha hRead (hOrders j hj').2 (hVac j hj')
      have hA' : grassmannScalarPart G.modes (F (j+1)) =
          grassmannScalarPart G.modes (F j) * Complex.exp (vacNative j) := hA
      refine ⟨?_, ?_⟩
      · let f : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes := t • LinearMap.id
        let K i := -z j * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
        let B := bilinearForm G.modes (Matrix.diagonal fun i => K i / ζ j)
        have hMap : diracScalarGeneratorMap (n := G.modes) t id id = f := by
          rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
        have hReadAdd : ∀ X Y, read (j+1) (X+Y) = read (j+1) X + read (j+1) Y :=
          finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ G.grid κ ρ (s (j+1))
        have hShift : P (j+1) (read (j+1) (sample (j+1) - raw j)) = P (j+1) B := by
          have h := physicalT3_nativeRegularPlanarRestart_of_finiteAt G A V j κ ρ hκ hρ
            (hS (j+1)) (hN j hj')
          have hZk : KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1 = z j :=
            congrArg (fun v : KernelState (physicalKernelChart A false) (j+1) => KernelChart.z v.1)
              (hHist.eq_state (j+1)).symm
          simp only [hZk] at h
          change P (j+1) (read (j+1) (sample (j+1))) =
            P (j+1) (read (j+1) (G.periodize D hκ.le hρ (j+1) (N (j+1)) (hN j hj')) +
              bilinearForm G.modes (Matrix.diagonal fun i =>
                -(z j / ζ j) * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i))) at h
          have hB : (bilinearForm G.modes (Matrix.diagonal fun i =>
              -(z j / ζ j) * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i))) = B := by
            congr 1
            apply congrArg Matrix.diagonal
            funext i
            simp only [K, div_eq_mul_inv]
            ring
          have hSum : sample (j+1) = (sample (j+1) - raw j) + raw j :=
            (sub_add_cancel _ _).symm
          rw [← hRaw j hj', hB, hSum, hReadAdd, map_add, map_add, add_comm (P (j+1) (read (j+1) (raw j)))] at h
          exact add_right_cancel h
        have hAlt : read (j+1) (alt j (out j)) = read (j+1) (out j) := by
          have ha := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ G.grid κ ρ (s j / 2)
            hρ (half_pos (hs j)) (out j)
            ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j / 2) hρ (half_pos (hs j)) _).mp
              (hBalOut j (hBal j hj'.le))) hτ
          have hτeq : G.flavorTwist D = finiteVolumeBBFFlavorTwist D.shell.p θ := rfl
          have hScale : s j / 2 = infraredScale D.shell (j+1) :=
            (infraredScale_succ D.shell j).symm
          simp only [hScale] at ha
          simp only [alt, read, CoefficientRgSampledPhysicalGrid.read, τ, hτeq, hScale]
          exact ha
        have hPP : ∀ X, P (j+1) (P (j+1) X) = P (j+1) X := by
          intro X
          simp only [P, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
          rw [show (G.projection D (j+1)).comp (G.projection D (j+1)) = G.projection D (j+1) from
            finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)]
        simp only [physicalT3NativeRegularPrepared, Nat.succ_ne_zero, ite_false]
        change P (j+1) (ExteriorAlgebra.map (diracScalarGeneratorMap t id id)
          (finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes (F (j+1)))⁻¹ • F (j+1)) +
            bilinearForm G.modes (Matrix.diagonal K))) = _
        rw [hMap, map_add, finiteVolumeConnectedInteraction_map, map_smul, hA', hConnected,
          physicalT3_nativeRegularKinetic_map K (ζ j) t ht, hSucc, hReadAdd, map_add, map_add,
          hPP, hAlt, hShift]
      · rw [hA', hScalar, ← Complex.exp_add, Finset.sum_range_succ, add_assoc]
  refine ⟨U, fun j hj => ⟨hBal j hj, hClose j hj, hPrefix j hj⟩, hTerm, ?_⟩
  intro j hj
  have hOrder := physicalT3_nativeRegularVacuumOrder_eq_chart_of_projection G hHist UV κ ρ j
    (U j) (hPrefix j hj.le).1
  exact ⟨(hOrders j hj).1, (hVac j hj).congr (fun r => congrArg norm (hOrder r).symm)⟩

end

end TiltedIsing.Impl.RG.Packet3
