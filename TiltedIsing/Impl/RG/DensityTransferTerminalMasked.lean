-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalDictionary
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import TiltedIsing.Impl.RG.DensityTransferNativeCumulant
import TiltedIsing.Impl.RG.DensityTransferTerminalHistoryMass
public import TiltedIsing.Impl.RG.DensityTransferSampling
import TiltedIsing.Impl.RG.WardMixedMaskedRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
public import TiltedIsing.Impl.Reference.LabelledNorm
import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge

/-! # Masked terminal scalar at a fixed ordinary order -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem terminalScalar_eq_emptyPlacement {b : ℕ} {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) (C : Fin (irDim c L) → ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (x : ∀ i, Fin (f i) → ℝ × ℝ) :
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (x i l)
    let P (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (x i l), (0 : GeneratorSpace (irDim c L)))
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i))))) =
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) P)) := by
  intro X P
  let m := irDim c L
  let Z : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m := 0
  let Q := (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap Z
  have hW : (fun i => ExteriorAlgebra.map Q (splitAlg (substitute (X i)))) = P := by
    funext i
    simp only [X, P, splitAlg, substitute, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    have h := nativeOrdinary_split_shift_occurrenceJet c L T a (β i l) (dirs i l) (x i l)
    apply Prod.ext
    · change ((LinearMap.prod xiGen phiGen) (shiftGen
        (nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (x i l)))).1 = _
      have hfst := congrArg (fun z : GeneratorSpace m × GeneratorSpace m => z.1) h
      exact hfst
    · rfl
  rw [← hW, gaussianCovarianceJointCumulant_map_external (Matrix.diagonal C) Z,
    scalarPart_phiEmbed, scalarPart_phiEmbed, SiteCluster.algebraMapInv_map]

/-- The signed finite-volume history density in the empty fermion
placement of the terminal scalar. -/
@[expose] noncomputable def p8TerminalHistoryDensity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (x : ∀ i, Fin (f i) → ℝ × ℝ) : ℂ := by
  classical
  exact
    let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
    let role := referenceUV_torusPlacedRole β k
    if hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      let q := firstTreeRoleCount role .fastBlack
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k hb
      let pos (z : JetKernelOneStepInputSlots f) := x z.1 z.2
      let b (l : Fin q) := pick (.inl l)
      let w (l : Fin q) := pick (.inr (.inl l))
      let M := nativeOrdinaryLabelledPlacementCovariance D g j L
          (fun l => (β (b l).1 (b l).2).1) (fun l => (β (w l).1 (w l).2).1)
          (pos ∘ b) (pos ∘ w)
          (fun l => dirs (b l).1 (b l).2) (fun l => dirs (w l).1 (w l).2)
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
          nativePositionHistoryDensity A M H.1.val H.2.val
    else 0

/-- The terminal cumulant retains no fermions. Its scalar is the signed sum
over the empty-placement histories, with zero contribution when the
fast colours are unbalanced. -/
theorem p8TerminalScalar_eq_emptyPlacementHistories
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (x : ∀ i, Fin (f i) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map ![(1,0),(0,1)]
    let V (i : Fin (r+1)) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (x i l)
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun i => splitAlg (substitute (V i))))) =
      p8TerminalHistoryDensity D g j L β dirs x := by
  classical
  intro c T a dir V
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  let y (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ := Sum.elim (x i) Fin.elim0
  let S : ∀ i, Finset (Fin (f i)) := fun _ => ∅
  have hk : referenceUV_hasUniquePlacementLabels k := fun l => Fin.elim0 l
  have hS : referenceUV_placedSlots k = S := by
    funext i
    simp [referenceUV_placedSlots, k, S]
  rw [terminalScalar_eq_emptyPlacement c L T a (nativeReceivingCovariance D g L j) β dir x]
  unfold p8TerminalHistoryDensity
  dsimp only
  split_ifs with hb
  · have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs S k hk hS hb y
    dsimp only at h
    simp only [S, Finset.notMem_empty, ite_false, y, Sum.elim_inl] at h
    rw [h, scalarPart_phiEmbed, map_smul, smul_eq_mul]
    have hn : firstTreeRoleCount role .external = 0 := by
      have hCard := Fintype.card_congr (nativeCenteredExternalLabels β k hk)
      simpa only [hS, S, Finset.card_empty, Finset.sum_const_zero, Fintype.card_fin] using hCard
    rw [show ∀ v : Fin (firstTreeRoleCount role .external) → GeneratorSpace (irDim c L),
        ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ _ v) = 1 from fun v => by
          rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
          simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
            ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate,
            hn, pow_zero], mul_one]
    apply Finset.sum_congr rfl
    intro H _
    rw [referenceUV_markedDensity_eq_nativePositionHistoryDensity, nativeCenteredRetainedWord_coord_eq_one, mul_one]
  · have h := nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a
      (Matrix.diagonal (nativeReceivingCovariance D g L j)) β k dir
      (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c L)) y hb
    simp only [nativeOrdinaryPlacedJetWord, k, Option.elim_none, y, Sum.elim_inl] at h
    rw [h, map_zero, map_zero]

/-- The fixed-order terminal graph sums the independently masked incoming
rows. Each transfer is tested on its own restored coefficient measure,
and the factorial counts only the ordinary vertices. -/
theorem p8Graph_hasSum_of_transferRows
    (window : Window) (g : ℂ) (j r : ℕ) {n : ℕ} {I : Fin (n + 1) → Type}
    (f src : ∀ i, I i → ℕ)
    (β : ∀ i v, Fin (f i v) → Bool × Bool)
    (dirs : ∀ i v, Fin (f i v) → List (Fin 2))
    (q : ∀ i v, Fin (src i v) → ℤ × ℤ)
    (U : ∀ i v, VectorMeasure ((Fin (f i v) ⊕ Fin (src i v)) → ℝ × ℝ) ℂ)
    [∀ i v, IsFiniteMeasure (U i v).variation]
    (X : Fin (n + 1) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (hX : ∀ i, parityMap _ (X i) = X i) :
    let c := packet7InitialRadius window.D
    let T := c / 2 * window.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos window.D) window.pos⟩
    let a : ℂ := (Real.sqrt ((c / 2)^3 * (packet7C3Parameters window.D).sqrtDisc) : ℂ)⁻¹
    let C := nativeReceivingCovariance window.D g window.L j
    let Q := nativeReceivingLowModeProjection c window.L j
    let rows i v := finiteWindowTransferWord window (β i v) (dirs i v) (q i v) (U i v)
    (∀ i u, HasSum (fun v => (basis _).coord u (Q (rows i v)))
      ((basis _).coord u (Q (X i)))) →
    HasSum (fun p : ∀ i, I i =>
      (r.factorial : ℂ)⁻¹ * ∫ᵛ y,
        (∏ i, ∏ l, (finiteWindowTransferCharacter T (y i (.inr l)) (q i (p i) l))⁻¹) *
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (f i (p i)) (fun l =>
            nativeOrdinaryOccurrenceJet c window.L T a (β i (p i) l)
              ((dirs i (p i) l).map ![(1,0),(0,1)]) (y i (.inl l))))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
          (fun i => referenceUV_restoreCoefficient T (U i (p i)))])
      (p8Graph c window.L C r (n := n) X scalarPart) := by
  intro c T a C Q rows hRows
  have hMask (Y : Alg (irDim c window.L)) : scalarPart (Q Y) = scalarPart Y := by
    change (basis _).repr (torus _ Y) ∅ = (basis _).repr Y ∅
    rw [repr_torus, Finset.prod_empty, one_mul]
  have h := (WardMerger.wardMaskedCumulant_hasSum_of_slotRows window.D g window.L j
    rows X scalarPart hMask (fun i u => (hRows i u).summable.norm) hRows).mul_left
      ((r.factorial : ℂ)⁻¹)
  rw [← p8Graph_eq c window.L C r X hX scalarPart, map_smul, map_smul, smul_eq_mul]
  refine h.congr_fun fun p => ?_
  have hPair := nativeTransferWord_cumulant_eq_integral window g j
    (fun i => β i (p i)) (fun i => dirs i (p i)) (fun i => q i (p i))
    (fun i => U i (p i)) ∅
  exact (congrArg ((r.factorial : ℂ)⁻¹ * ·) hPair).symm

/-- The area-normalized terminal graph is the sum over the same masked
incoming tuples after replacing each scalar by its signed history density. -/
theorem p8Graph_hasSum_of_transferHistories
    (window : Window) (g : ℂ) (j r : ℕ) {n : ℕ} {I : Fin (n + 1) → Type}
    (f src : ∀ i, I i → ℕ)
    (β : ∀ i v, Fin (f i v) → Bool × Bool)
    (dirs : ∀ i v, Fin (f i v) → List (Fin 2))
    (q : ∀ i v, Fin (src i v) → ℤ × ℤ)
    (U : ∀ i v, VectorMeasure ((Fin (f i v) ⊕ Fin (src i v)) → ℝ × ℝ) ℂ)
    [∀ i v, IsFiniteMeasure (U i v).variation]
    (X : Fin (n + 1) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (hX : ∀ i, parityMap _ (X i) = X i)
    (hf : ∀ i v, Even (f i v)) :
    let c := packet7InitialRadius window.D
    let T := c / 2 * window.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos window.D) window.pos⟩
    let C := nativeReceivingCovariance window.D g window.L j
    let Q := nativeReceivingLowModeProjection c window.L j
    let rows i v := finiteWindowTransferWord window (β i v) (dirs i v) (q i v) (U i v)
    (∀ i u, HasSum (fun v => (basis _).coord u (Q (rows i v)))
      ((basis _).coord u (Q (X i)))) →
    HasSum (fun p : ∀ i, I i =>
      ((window.L : ℂ)^2)⁻¹ * ((r.factorial : ℂ)⁻¹ * ∫ᵛ y,
        (∏ i, ∏ l, (finiteWindowTransferCharacter T (y i (.inr l)) (q i (p i) l))⁻¹) *
        p8TerminalHistoryDensity window.D g j window.L (fun i => β i (p i))
          (fun i => dirs i (p i)) (fun i l => y i (.inl l))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
          (fun i => referenceUV_restoreCoefficient T (U i (p i)))]))
      (((window.L : ℂ)^2)⁻¹ * p8Graph c window.L C r (n := n) X scalarPart) := by
  intro c T C Q rows hRows
  have h := p8Graph_hasSum_of_transferRows window g j r f src β dirs q U X hX hRows
  refine (h.mul_left ((window.L : ℂ)^2)⁻¹).congr_fun fun p => ?_
  apply congrArg (fun z : ℂ => ((window.L : ℂ)^2)⁻¹ * ((r.factorial : ℂ)⁻¹ * z))
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  exact congrArg
    ((∏ i, ∏ l, (finiteWindowTransferCharacter T (y i (.inr l)) (q i (p i) l))⁻¹) * ·)
    (p8TerminalScalar_eq_emptyPlacementHistories window.D g j window.L (fun i => hf i (p i))
      (fun i => β i (p i)) (fun i => dirs i (p i)) (fun i l => y i (.inl l))).symm

private theorem tsum_terminalInputProduct {n : ℕ} {I : Fin n → Type}
    (M : ∀ i, I i → ℝ≥0∞) :
    (∑' x : ∀ i, I i, ∏ i, M i (x i)) = ∏ i, ∑' z, M i z := by
  induction n with
  | zero => simp
  | succ n ih =>
      let e := Fin.consEquiv I
      have h (p : I 0 × (∀ i : Fin n, I i.succ)) :
          (∏ i, M i (e p i)) = M 0 p.1 * ∏ i : Fin n, M i.succ (p.2 i) := by
        rw [Fin.prod_univ_succ]
        rfl
      calc
        _ = ∑' p : I 0 × (∀ i : Fin n, I i.succ), ∏ i, M i (e p i) := (e.tsum_eq _).symm
        _ = ∑' x : I 0, M 0 x * ∑' y : ∀ i : Fin n, I i.succ, ∏ i, M i.succ (y i) := by
          simp_rw [h, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
        _ = _ := by rw [ih, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

/-- A per-tuple estimate for the signed area-normalized terminal graph
sums against the separate incoming masses of its ordinary and source slots. -/
theorem p8Graph_enorm_le_of_transferTuplePrice
    (window : Window) (g : ℂ) (j r : ℕ) {n : ℕ} {I : Fin (n + 1) → Type}
    (f src : ∀ i, I i → ℕ)
    (β : ∀ i v, Fin (f i v) → Bool × Bool)
    (dirs : ∀ i v, Fin (f i v) → List (Fin 2))
    (q : ∀ i v, Fin (src i v) → ℤ × ℤ)
    (U : ∀ i v, VectorMeasure ((Fin (f i v) ⊕ Fin (src i v)) → ℝ × ℝ) ℂ)
    [∀ i v, IsFiniteMeasure (U i v).variation]
    (X : Fin (n + 1) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (hX : ∀ i, parityMap _ (X i) = X i)
    (hf : ∀ i v, Even (f i v)) (κ ρ : ℝ) (C₀ : ℝ≥0∞)
    (B : Fin (n + 1) → ℝ≥0∞) :
    let c := packet7InitialRadius window.D
    let T := c / 2 * window.L
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos window.D) window.pos
    letI : Fact (0 < T) := ⟨hT⟩
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) hT⟩
    let C := nativeReceivingCovariance window.D g window.L j
    let Q := nativeReceivingLowModeProjection c window.L j
    let rows i v := finiteWindowTransferWord window (β i v) (dirs i v) (q i v) (U i v)
    let mass i v := nativeJetMass T κ ρ R R (dirs i v) (U i v)
    let term (p : ∀ i, I i) :=
      ((window.L : ℂ)^2)⁻¹ * ((r.factorial : ℂ)⁻¹ * ∫ᵛ y,
        (∏ i, ∏ l, (finiteWindowTransferCharacter T (y i (.inr l)) (q i (p i) l))⁻¹) *
        p8TerminalHistoryDensity window.D g j window.L (fun i => β i (p i))
          (fun i => dirs i (p i)) (fun i l => y i (.inl l))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
          (fun i => referenceUV_restoreCoefficient T (U i (p i)))])
    (∀ i u, HasSum (fun v => (basis _).coord u (Q (rows i v)))
      ((basis _).coord u (Q (X i)))) →
    (∀ p, ‖term p‖ₑ ≤ C₀ * ∏ i, mass i (p i)) →
    (∀ i, (∑' v, mass i v) ≤ B i) →
    ‖((window.L : ℂ)^2)⁻¹ * p8Graph c window.L C r (n := n) X scalarPart‖ₑ ≤
      C₀ * ∏ i, B i := by
  intro c T hT R C Q rows mass term hRows hPrice hMass
  have h := p8Graph_hasSum_of_transferHistories window g j r f src β dirs q U X hX hf hRows
  change HasSum term _ at h
  rw [← h.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum hPrice).trans ?_)
  rw [ENNReal.tsum_mul_left, tsum_terminalInputProduct]
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hMass i) _

/-- In the empty fermion placement, the two opposite transfer characters
are the same periodic Fourier test used by the terminal history. -/
theorem p8TerminalSourceTest_eq_transferCharacters (T : ℝ) (n : ℤ × ℤ)
    (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    let p := packet7C3WardPeriodicMode T n
    o4WardSamplingPhase (-p) (x (.inr 0)) * o4WardSamplingPhase p (x (.inr 1)) =
      ∏ l : Fin 2, (finiteWindowTransferCharacter T (x (.inr l))
        (if l = 0 then -n else n))⁻¹ := by
  intro p
  have hneg : packet7C3WardPeriodicMode T (-n) = -p := by
    ext <;> simp [p, packet7C3WardPeriodicMode, mul_neg]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Fin.prod_univ_two]
  simp only [ite_true, h10, ite_false, finiteWindowTransferCharacter_inv_eq_fourier,
    hneg, p, o4WardSamplingPhase, dot, momentumPairing]

private theorem terminalHistoryTest_eq_transferDensity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k)) (n : ℤ × ℤ)
    (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :
    let T := packet7InitialRadius D/2*L
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
    let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := ∏ l, o4WardSamplingPhase (v l) (x l)
    let pos k := y (pick k).1 (.inl (pick k).2)
    let M := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    (∏ l : Fin 2, (finiteWindowTransferCharacter T
      (y (keep l).1 (.inr (keep l).2)) (if l = 0 then -n else n))⁻¹) *
      nativePositionHistoryDensity A M H.1.val H.2.val =
      nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val pick χ ψ dirs keep
        (.inr 0) F y := by
  intro T p v e u F pos M
  unfold nativeMixedLabelledRestoredWordTest
  dsimp only
  let out : (Fin 0 ⊕ Fin 2) → ℝ × ℝ := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr)
    (fun l => y (keep l).1 (.inr (keep l).2))
  have hv (z : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      (∏ l, o4WardSamplingPhase (v l) (z l)) =
        o4WardSamplingPhase (-p) (z (.inr 0)) * o4WardSamplingPhase p (z (.inr 1)) := by
    simp [Fintype.prod_sum_type, Fin.prod_univ_two, v]
  rw [referenceUV_markedDensity_eq_nativePositionHistoryDensity,
    nativeCenteredRetainedWord_coord_eq_one, mul_one]
  change _ = (referenceUV_liftSign (referenceUV_wrapImages T (.inr 0) out) *
    (∏ l, o4WardSamplingPhase (v l) (referenceUV_wrapReanchor T (.inr 0) out l))) * _
  rw [hv, p8TerminalSourceTest_wrap T n out]
  exact congrArg (· * nativePositionHistoryDensity A M H.1.val H.2.val)
    (p8TerminalSourceTest_eq_transferCharacters T n out).symm

/-- One terminal history contributes its opposite-frequency Fourier readout
with the conversion from the rooted period area to the receiving torus area.
Its absolute value is bounded by the incoming weighted variation. -/
theorem p8TerminalHistory_areaIntegral_eq_fourier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
    (hb : A.blackVertex = fun k => (pick (.inl k)).1)
    (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
    (hf : ∀ k, Even (f k)) (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ) (κ : ℝ) (hκ : 0 ≤ κ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H root χ ψ dirs keep (.inr 0) U 1
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let pos y k := y (pick k).1 (.inl (pick k).2)
    let M y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos y ∘ Sum.inl) (pos y ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    let integral := ((L : ℂ)^2)⁻¹ * (∫ᵛ y,
        (∏ l : Fin 2, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) (if l = 0 then -n else n))⁻¹) *
          nativePositionHistoryDensity A (M y) H.1.val H.2.val
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ])
    let R := ((2 : ℝ)^j)⁻¹
    IsFiniteMeasure ν.variation ∧
      integral = ((c / 2 : ℝ) : ℂ)^2 * p8IndexedFourierChildReadout ν v ∧
      ‖integral‖ₑ ≤ ‖(((c / 2 : ℝ) : ℂ)^2 : ℂ)‖ₑ *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂ν.variation := by
  intro D c T p v ν τ pos M integral R
  have h := p8PlacedFourier P i g j hz hL A pick hb hw H root χ ψ dirs hd hf
    (by simp : Even 0) keep U v
  suffices hFourier : integral = ((c / 2 : ℝ) : ℂ)^2 * p8IndexedFourierChildReadout ν v by
    refine ⟨h.1, hFourier, ?_⟩
    rw [hFourier, enorm_mul]
    exact mul_le_mul_right (p8IndexedFourierChildReadout_enorm_le_terminalWeight R T κ hκ ν v) _
  dsimp only [integral]
  rw [h.2]
  have hScale : (((c / 2 : ℝ) : ℂ)^2) * ((T : ℂ)^2)⁻¹ = ((L : ℂ)^2)⁻¹ := by
    have hc : (((c / 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (packet7InitialRadius_half_pos D).ne'
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [show (T : ℂ) = ((c / 2 : ℝ) : ℂ) * (L : ℂ) from Complex.ofReal_mul _ _]
    field_simp
  rw [← mul_assoc, hScale]
  apply congrArg ((((L : ℂ)^2)⁻¹) * ·)
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  exact terminalHistoryTest_eq_transferDensity D g j L A pick H χ ψ dirs keep n y

/-- Total-variation convergence of a terminal history gives the volume
limit of its area-normalized readout along converging opposite transfers. -/
theorem p8TerminalFourier_tendsto_at_movingTransfer_of_variation
    (D : AdaptedInfraredCutoffData)
    (U : ℝ → VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (U L).variation] [IsFiniteMeasure V.variation]
    (hU : Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0))
    (p : ℝ × ℝ) (n : ℝ → ℤ × ℤ)
    (hSample : Tendsto (fun L => packet7C3WardPeriodicMode (packet7InitialRadius D / 2 * L) (n L))
      atTop (𝓝 p)) :
    let d := packet7InitialRadius D / 2
    let T (L : ℝ) := d * L
    let sample (L : ℝ) := packet7C3WardPeriodicMode (T L) (n L)
    let v (L : ℝ) : Fin 0 ⊕ Fin 2 → ℝ × ℝ :=
      Sum.elim Fin.elim0 (fun l => if l = 0 then -sample L else sample L)
    let vPlane : Fin 0 ⊕ Fin 2 → ℝ × ℝ :=
      Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    Tendsto (fun L => (d : ℂ)^2 * p8IndexedFourierChildReadout (U L) (v L)) atTop
      (𝓝 ((d : ℂ)^2 * p8IndexedFourierChildReadout V vPlane)) := by
  intro d T sample v vPlane
  refine (p8IndexedFourierChildReadout_tendsto U V hU v vPlane ?_).const_mul _
  rintro (l | l)
  · exact Fin.elim0 l
  by_cases hl : l = 0
  · simpa only [v, vPlane, Sum.elim_inr, ite_eq_left hl] using hSample.neg
  · simpa only [v, vPlane, Sum.elim_inr, ite_eq_right hl] using hSample

/-- Total-variation convergence of a terminal history gives the volume
limit of its area-normalized readout at the rounded opposite transfers. -/
theorem p8TerminalFourier_tendsto_of_variation
    (D : AdaptedInfraredCutoffData)
    (U : ℝ → VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (U L).variation] [IsFiniteMeasure V.variation]
    (hU : Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0))
    (p : ℝ × ℝ) :
    let d := packet7InitialRadius D / 2
    let T (L : ℝ) := d * L
    let sample (L : ℝ) := packet7C3WardPeriodicMode (T L) (packet8RoundedTransfer (T L) p)
    let v (L : ℝ) : Fin 0 ⊕ Fin 2 → ℝ × ℝ :=
      Sum.elim Fin.elim0 (fun l => if l = 0 then -sample L else sample L)
    let vPlane : Fin 0 ⊕ Fin 2 → ℝ × ℝ :=
      Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    Tendsto (fun L => (d : ℂ)^2 * p8IndexedFourierChildReadout (U L) (v L)) atTop
      (𝓝 ((d : ℂ)^2 * p8IndexedFourierChildReadout V vPlane)) := by
  let T (L : ℝ) := packet7InitialRadius D / 2 * L
  have hT : Tendsto T atTop atTop :=
    tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)
  exact p8TerminalFourier_tendsto_at_movingTransfer_of_variation D U V hU p
    (fun L => packet8RoundedTransfer (T L) p) ((tendsto_packet8RoundedTransfer_modes p).1.comp hT)

/-- At zero retained fermion degree, the incoming degree weight absorbs
the history count and all derivative factors. The two source slots account
for the two powers in the engineering weight. -/
theorem p8TerminalHistoryPrice_le_degreeWeight
    {r q J : ℕ} (hq : r+1 ≤ q) (hJ : J ≤ 4*q)
    {B G R ρ : ℝ} (hB : 0 ≤ B) (hG : 0 < G) (hR : 0 < R)
    (hρ : 16 * Real.sqrt G ≤ ρ) :
    (4 : ℝ)^(2*q) * ((B/R)^(r+1) * (G*R)^(q-(r+1)) * (2*R)^J) ≤
      (B/G)^(r+1) * (ρ * Real.sqrt R)^(2*q) * R^(J+2) / (R^2)^(r+2) := by
  have hDigits : (4 : ℝ)^(2*q) * (2 : ℝ)^J ≤ (16 : ℝ)^(2*q) := by
    calc
      _ ≤ (4 : ℝ)^(2*q) * (2 : ℝ)^(4*q) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hJ) (by positivity)
      _ = _ := by
        rw [show 4*q = 2*(2*q) by omega, pow_mul (2 : ℝ) 2, ← mul_pow]
        norm_num
  have hDegree : (4 : ℝ)^(2*q) * (2 : ℝ)^J * G^q ≤ ρ^(2*q) := by
    refine (mul_le_mul_of_nonneg_right hDigits (pow_nonneg hG.le _)).trans ?_
    rw [show G^q = (Real.sqrt G)^(2*q) by rw [pow_mul, Real.sq_sqrt hG.le], ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hρ _
  have hRatio : (B / R)^(r+1) * (G*R)^(q-(r+1)) =
      (B/G)^(r+1) * (G*R)^q / (R^2)^(r+1) := by
    have hPow : (G*R)^q = (G*R)^(q-(r+1)) * (G*R)^(r+1) := by
      rw [← pow_add, Nat.sub_add_cancel hq]
    have hStep : (B/G)^(r+1) * (G*R)^(r+1) = (B/R)^(r+1) * (R^2)^(r+1) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    apply (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hR.ne'))).mpr
    rw [hPow]
    calc
      _ = (G*R)^(q-(r+1)) * ((B/R)^(r+1) * (R^2)^(r+1)) := by ring
      _ = _ := by rw [← hStep]; ring
  rw [hRatio, mul_pow (2 : ℝ) R, mul_pow G R, mul_pow ρ (Real.sqrt R), pow_mul (Real.sqrt R),
    Real.sq_sqrt hR.le]
  calc
    _ = (B/G)^(r+1) * ((4 : ℝ)^(2*q) * (2 : ℝ)^J * G^q) *
        (R^q * R^J / (R^2)^(r+1)) := by ring
    _ ≤ (B/G)^(r+1) * ρ^(2*q) * (R^q * R^J / (R^2)^(r+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDegree (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_succ (R^2) (r+1), pow_add R J 2]
      field_simp

/-- A uniform weighted-variation estimate for the histories of one tuple
pays the terminal factorial and degree weights after summing the histories. -/
theorem p8TerminalHistorySum_enorm_le_of_weightedHistory
    {r q J : ℕ} (b w : Fin q → Fin (r+2)) (hJ : J ≤ 4*q)
    {B G R ρ : ℝ} (hB : 0 ≤ B) (hG : 0 < G) (hR : 0 < R)
    (hρ : 16 * Real.sqrt G ≤ ρ)
    (M : ℝ≥0∞) (emit : JetKernelOneStepWickHistories b w → ℂ) :
    let price := (B/R)^(r+1) * (G*R)^(q-(r+1)) * (2*R)^J
    (∀ H, ‖emit H‖ₑ ≤ ENNReal.ofReal price * M) →
    ‖(r.factorial : ℂ)⁻¹ * ∑ H, emit H‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) *
        ((B/G)^(r+1) * (ρ * Real.sqrt R)^(2*q) * R^(J+2) / (R^2)^(r+2))) * M := by
  classical
  intro price hPrice
  let I := JetKernelOneStepWickHistories b w
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp
  let H₀ : I := Classical.choice hNonempty
  have hTree : H₀.1.val.toList.length = r+1 := by
    simpa using wickSpanningTrees_card H₀.1.property
  have hq : r+1 ≤ q := by
    rw [← hTree]
    simpa using Fintype.card_le_of_embedding (jetKernelOneStepHistoryBlackEmbedding H₀.2.val)
  let n := Nat.card I
  have hFac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hCount : (4 : ℝ)^(r+2) * n ≤ r.factorial * (4 : ℝ)^(2*q) := by
    let v := Sum.elim b w
    have hFibres : (∑ i, Nat.card {k : Fin q ⊕ Fin q // v k = i}) = 2*q := by
      have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv v)
      simpa only [Fintype.card_sigma, Nat.card_eq_fintype_card, Fintype.card_sum,
        Fintype.card_fin, two_mul] using hc
    have h := p8HistoryCount b w
    rw [Finset.prod_pow_eq_pow_sum, hFibres] at h
    exact_mod_cast h
  have hCoeff : ((r.factorial : ℝ)⁻¹ * n) * price ≤
      (4 : ℝ)⁻¹^(r+2) *
        ((B/G)^(r+1) * (ρ * Real.sqrt R)^(2*q) * R^(J+2) / (R^2)^(r+2)) := by
    have hFour : (0 : ℝ) < 4^(r+2) := by positivity
    have hN : (r.factorial : ℝ)⁻¹ * n ≤ (4 : ℝ)⁻¹^(r+2) * (4 : ℝ)^(2*q) := by
      rw [inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul]
      apply (div_le_div_iff₀ hFac hFour).mpr
      rw [mul_comm (n : ℝ), mul_comm ((4 : ℝ)^(2*q))]
      exact hCount
    calc
      _ ≤ ((4 : ℝ)⁻¹^(r+2) * (4 : ℝ)^(2*q)) * price :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (4 : ℝ)⁻¹^(r+2) * ((4 : ℝ)^(2*q) * price) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (p8TerminalHistoryPrice_le_degreeWeight hq hJ hB hG hR hρ) (by positivity)
  have hSum : ‖∑ H, emit H‖ₑ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal price * M) := by
    calc
      _ ≤ ∑ H : I, ‖emit H‖ₑ := enorm_sum_le Finset.univ emit
      _ ≤ ∑ _ : I, ENNReal.ofReal price * M := Finset.sum_le_sum fun H _ => hPrice H
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_right hSum _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCoeff) _

/-- On the two-source terminal tuple, the absorbed engineering factors are
exactly the product of the native jet masses of its incoming words. -/
theorem p8TerminalHistorySum_enorm_le_of_weightedJetTuple
    {r q : ℕ} {f src : Fin (r+2) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (keep : Fin 2 ≃ Σ i, Fin (src i))
    (b w : Fin q → Fin (r+2))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i l, (dirs i l).length ≤ 2)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (T κ : ℝ) {B G R ρ : ℝ} [Fact (0 < R*T)]
    (hB : 0 ≤ B) (hG : 0 < G) (hR : 0 < R) (hρ : 16 * Real.sqrt G ≤ ρ)
    (emit : JetKernelOneStepWickHistories b w → ℂ) :
    let J := ∑ i, ordinaryJetOrder (dirs i)
    let M := ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U i).variation
    let price := (B/R)^(r+1) * (G*R)^(q-(r+1)) * (2*R)^J
    (∀ H, ‖emit H‖ₑ ≤ ENNReal.ofReal price * M) →
    ‖(r.factorial : ℂ)⁻¹ * ∑ H, emit H‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) *
        ∏ i, nativeJetMass T κ ρ R R (dirs i) (U i) := by
  classical
  intro J M price hPrice
  have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ 16 * Real.sqrt G).trans hρ
  have hf : (∑ i, f i) = 2*q := by
    have h := Fintype.card_congr pick
    simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, two_mul, add_zero] using h.symm
  have hm : (∑ i, src i) = 2 := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using (Fintype.card_congr keep).symm
  have hJ : J ≤ 4*q := calc
    J ≤ ∑ i, 2 * f i := Finset.sum_le_sum fun i _ => by
      calc
        ordinaryJetOrder (dirs i) ≤ ∑ _ : Fin (f i), (2 : ℕ) :=
          Finset.sum_le_sum fun l _ => hDirs i l
        _ = _ := by simp [Nat.mul_comm]
    _ = 4*q := by rw [← Finset.mul_sum, hf]; omega
  have hProduct :
      (∏ i, nativeJetMass T κ ρ R R (dirs i) (U i)) =
        ENNReal.ofReal ((ρ * Real.sqrt R)^(2*q) * R^(J+2) / (R^2)^(r+2)) * M := by
    unfold nativeJetMass
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    congr 2
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, hf, hm, J, mul_pow]
    rw [Nat.cast_id, ← pow_mul R 2, Nat.mul_comm (r+2) 2]
  refine (p8TerminalHistorySum_enorm_le_of_weightedHistory b w hJ hB hG hR hρ M emit hPrice).trans_eq ?_
  rw [hProduct, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The selected complex terminal tuple satisfies the signed history price
on the actual incoming weighted coefficient measures. -/
theorem p8PlacedTerminalTuple_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      {L : ℝ}, 0 < L →
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D/2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {r q t : ℕ} {f src : Fin (r+2) → ℕ}, t = 0 →
    ∀ (A : GaussianOccurrenceFamily (Fin (r+2)) (q+q+t))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k)),
    A.blackVertex = (fun k => (pick (.inl k)).1) →
    A.whiteVertex = (fun k => (pick (.inr (.inl k))).1) →
    ∀ (_root : Fin (r+2)) (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ),
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let phase (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :=
      ∏ l : Fin 2, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2))
        (if l = 0 then -n else n))⁻¹
    let pos y k := y (pick k).1 (.inl (pick k).2)
    let M y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos y ∘ Sum.inl) (pos y ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    ‖((L : ℂ)^2)⁻¹ * ((r.factorial : ℂ)⁻¹ * ∫ᵛ y,
        phase y * ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
          nativePositionHistoryDensity A (M y) H.1.val H.2.val
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ])‖ₑ ≤
      ‖(d : ℂ)^2‖ₑ * (ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) *
        ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hHist⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j L hL D d T R G _ _ κ ρ hκ hκCap hρ hz r q t f src ht A pick
    hb hw root χ ψ dirs hDirs hf keep U _ n τ phase pos M
  subst t
  let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let p := packet7C3WardPeriodicMode T n
  let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := ∏ l, o4WardSamplingPhase (v l) (x l)
  let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
  let ν (H : I) := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
    A pick H root χ ψ dirs keep (.inr 0) U 1
  let emit (H : I) := p8IndexedFourierChildReadout (ν H) v
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let part (H : I) (y : Y) := phase y * nativePositionHistoryDensity A (M y) H.1.val H.2.val
  have hF : Measurable F := Finset.measurable_prod _ (fun l _ =>
    (o4WardSamplingPhase_continuous (v l)).measurable.comp (measurable_pi_apply l))
  have hNorm (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp [F, o4WardSamplingPhase_norm]
  have hInt (H : I) : τ.Integrable (part H) := by
    have hExact : part H = _ := funext fun y =>
      terminalHistoryTest_eq_transferDensity D g j L A pick H χ ψ dirs keep n y
    rw [hExact]
    obtain ⟨hm, K, hK⟩ := mixedRestoredWordTest_measurable_bounded
      D g j L hL A e u H.1.val H.1.property H.2.val pick χ ψ dirs keep (.inr 0) F hF 1 hNorm
    let hFinite (k : Fin (r+2)) : IsFiniteMeasure (referenceUV_restoreCoefficient T (U k)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U k))
    have hτ : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite _
    exact Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hK)
  have hSplit : (fun y => phase y * ∑ H : I, nativePositionHistoryDensity A (M y) H.1.val H.2.val) =
      fun y => ∑ H : I, part H y := by
    funext y
    exact Finset.mul_sum ..
  rw [hSplit, VectorMeasure.integral_finsetSum _ (fun H _ => hInt H)]
  have hSum : ((L : ℂ)^2)⁻¹ * ∑ H : I, ∫ᵛ y, part H y ∂[ContinuousLinearMap.mul ℝ ℂ; τ] =
      (d : ℂ)^2 * ∑ H : I, emit H := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun H _ =>
      (p8TerminalHistory_areaIntegral_eq_fourier P i g j hz hL A pick hb hw H root χ ψ dirs hDirs hf
        keep U n κ hκ).2.1
  rw [← mul_assoc, mul_comm ((L : ℂ)^2)⁻¹, mul_assoc, hSum,
    ← mul_assoc, mul_comm ((r.factorial : ℂ)⁻¹), mul_assoc, enorm_mul]
  apply mul_le_mul_right
  refine p8TerminalHistorySum_enorm_le_of_weightedJetTuple pick keep _ _ dirs hDirs U T κ
    hB.le (by dsimp [G]; positivity) (by dsimp [R]; positivity) hρ emit ?_
  intro H
  obtain ⟨coeff, hCoeff, hWeight, _⟩ := hHist i g j hz hL κ hκ hκCap A e u pick
    χ ψ keep (.inr 0) dirs hDirs hb hw H hf (by simp) root
  have hν : coeff U = ν H := by
    rw [hCoeff U, nativeCenteredRetainedWord_coord_eq_one]
  have hVariation := (hWeight U).2.1
  rw [hν, nativeCenteredRetainedWord_coord_eq_one, enorm_one, one_mul] at hVariation
  refine (p8IndexedFourierChildReadout_enorm_le_terminalWeight R T κ hκ (ν H) v).trans
    (hVariation.trans_eq ?_)
  have hJ : (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
      (∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length) =
      ∑ k, ordinaryJetOrder (dirs k) := by
    let N (x : Σ k, Fin (f k)) := (dirs x.1 x.2).length
    rw [show (∑ k, ordinaryJetOrder (dirs k)) = ∑ x, N x from (Fintype.sum_sigma N).symm]
    rw [← pick.sum_comp N, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero]
  have hPrice :
      ENNReal.ofReal ((B/R)^(r+1) * (G*R)^(q-(r+1)) * (2*R)^(∑ k, ordinaryJetOrder (dirs k))) =
        ENNReal.ofReal (B/R)^(r+1) * ENNReal.ofReal ((G*R)^(q-(r+1))) *
          ENNReal.ofReal ((2*R)^(∑ k, ordinaryJetOrder (dirs k))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity : 0 ≤ B/R)]
  rw [hJ, hPrice]
  dsimp only [R, T, G, d, D]
  ac_rfl

/-- The actual opposite-transfer tuple price for the terminal graph,
including the zero contribution from unbalanced fast colours. -/
theorem p8TerminalTransferTuple_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      {L : ℝ}, 0 < L →
    let D := packet7C3SelectedChart P i
    let d := packet7InitialRadius D/2
    let T := d*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {r : ℕ} {f src : Fin (r+2) → ℕ}
      (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
    (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
    ∀ (keep : Fin 2 ≃ Σ k, Fin (src k))
      (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
      [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ) (q : ∀ k, Fin (src k) → ℤ × ℤ),
    (∀ l, q (keep l).1 (keep l).2 = if l = 0 then -n else n) →
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    ‖((L : ℂ)^2)⁻¹ * ((r.factorial : ℂ)⁻¹ * ∫ᵛ y,
        (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (q k l))⁻¹) *
          p8TerminalHistoryDensity D g j L β dirs (fun k l => y k (.inl l))
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ])‖ₑ ≤
      ‖(d : ℂ)^2‖ₑ * (ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1)) *
        ∏ k, nativeJetMass T κ ρ R R (dirs k) (U k)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hTuple⟩ := p8PlacedTerminalTuple_enorm_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j L hL D d T R G _ _ κ ρ hκ hκCap hρ hz r f src β dirs hDirs hf
    keep U _ n q hq τ
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  unfold p8TerminalHistoryDensity
  dsimp only
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · dsimp only [role, k] at hb
    have h : ∀ y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ,
        (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (q k l))⁻¹) =
          ∏ l : Fin 2, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2))
            (if l = 0 then -n else n))⁻¹ := by
      intro y
      let phase (x : Σ k, Fin (src k)) :=
        (finiteWindowTransferCharacter T (y x.1 (.inr x.2)) (q x.1 x.2))⁻¹
      rw [show (∏ k, ∏ l, (finiteWindowTransferCharacter T (y k (.inr l)) (q k l))⁻¹) =
        ∏ x, phase x from (Fintype.prod_sigma phase).symm, ← keep.prod_comp phase]
      exact Finset.prod_congr rfl fun l _ => by simp only [phase, hq l]
    have ht : firstTreeRoleCount role .external = 0 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (nativeCenteredExternalLabels β k (fun a => Fin.elim0 a))
    let pick := centeredProjectedWickSlot β k hb
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    have hBlack : A.blackVertex = fun k => (pick (.inl k)).1 := rfl
    have hWhite : A.whiteVertex = fun k => (pick (.inr (.inl k))).1 := rfl
    simp only [dite_eq_left hb, h]
    exact hTuple i g j hL κ ρ hκ hκCap hρ hz ht A pick hBlack hWhite 0
      (fun l => (β (pick (.inl l)).1 (pick (.inl l)).2).1)
      (fun l => (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1) dirs hDirs hf keep U n
  · dsimp only [role, k] at hb
    simp only [dite_eq_right hb, mul_zero, VectorMeasure.integral_zero, enorm_zero, zero_le]

/-- At fixed ordinary order, the selected terminal graph is bounded by
the ordinary and marked incoming slot masses on the receiving mask. -/
theorem p8Graph_enorm_le_of_selectedTransferRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (r : ℕ)
      (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let G := 384 / Real.pi^2
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Fin (r+2) → Type} (f src : ∀ k, I k → ℕ)
      (β : ∀ k u, Fin (f k u) → Bool × Bool) (dirs : ∀ k u, Fin (f k u) → List (Fin 2)),
    (∀ k u l, (dirs k u l).length ≤ 2) → (∀ k u, Even (f k u)) →
    ∀ (q : ∀ k u, Fin (src k u) → ℤ × ℤ) (n : ℤ × ℤ),
    (∀ p : ∀ k, I k, ∃ keep : Fin 2 ≃ Σ k, Fin (src k (p k)),
      ∀ l, q (keep l).1 (p (keep l).1) (keep l).2 = if l = 0 then -n else n) →
    ∀ (U : ∀ k u, VectorMeasure ((Fin (f k u) ⊕ Fin (src k u)) → ℝ × ℝ) ℂ)
      [∀ k u, IsFiniteMeasure (U k u).variation] (X : Fin (r+2) → Alg (irDim c L)),
    (∀ k, parityMap _ (X k) = X k) →
    let window : Window := ⟨D, L, hL, 0⟩
    let C := nativeReceivingCovariance D g L j
    let Q := nativeReceivingLowModeProjection c L j
    let rows k u := finiteWindowTransferWord window (β k u) (dirs k u) (q k u) (U k u)
    (∀ k v, HasSum (fun u => (basis _).coord v (Q (rows k u))) ((basis _).coord v (Q (X k)))) →
    ∀ E : Fin (r+2) → ℝ≥0∞,
    (∀ k, (∑' u, nativeJetMass T κ ρ R R (dirs k u) (U k u)) ≤ E k) →
    ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r (n := r+1) X scalarPart‖ₑ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * ∏ k, E k := by
  obtain ⟨B, κ₀, hB, hκ₀, hTuple⟩ := p8TerminalTransferTuple_enorm_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G _ _ κ ρ hκ hκCap hρ hz I f src β dirs hDirs hf
    q n hKeep U _ X hX window C Q rows hRows E hE
  have hGraph := p8Graph_enorm_le_of_transferTuplePrice window g j r f src β dirs q U X hX hf κ ρ
    (‖((c/2 : ℝ) : ℂ)^2‖ₑ * ENNReal.ofReal ((4 : ℝ)⁻¹^(r+2) * (B/G)^(r+1))) E hRows
  refine (hGraph ?_ hE).trans ?_
  · intro p
    obtain ⟨keep, hq⟩ := hKeep p
    rw [mul_assoc]
    exact hTuple i g j hL κ ρ hκ hκCap hρ hz (fun k => β k (p k)) (fun k => dirs k (p k))
      (fun k => hDirs k (p k)) (fun k => hf k (p k)) keep (fun k => U k (p k)) n (fun k => q k (p k)) hq
  · have hArea : ‖((c/2 : ℝ) : ℂ)^2‖ₑ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹) := by
      rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg]
      · apply ENNReal.ofReal_le_ofReal
        have hWidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2
        exact (pow_le_pow_left₀ (packet7InitialRadius_half_pos D).le hWidth 2).trans_eq (by norm_num)
      · exact (packet7InitialRadius_half_pos D).le
    apply mul_le_mul_left
    refine (mul_le_mul_left hArea _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), pow_succ' ((4 : ℝ)⁻¹) (r+2), mul_assoc]

/-- The terminal factorial price and small ordinary mass give a
geometric envelope for each signed two-slot order. -/
theorem p8TerminalOrderBudget_le_geometric {B G : ℝ} (hB : 0 ≤ B) (hG : 0 < G)
    {e : ℝ≥0∞} (hSmall : ENNReal.ofReal (B/G) * e ≤ (2 : ℝ≥0∞)⁻¹)
    (BX BY : ℝ≥0∞) (r : ℕ) :
    ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * (e^r * BX * BY) ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY * ((2 : ℝ≥0∞)⁻¹)^r := by
  let A := ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY
  let q := ENNReal.ofReal ((4 : ℝ)⁻¹) * ENNReal.ofReal (B/G) * e
  have hq : q ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h4 : ENNReal.ofReal ((4 : ℝ)⁻¹) ≤ 1 := by norm_num
    exact (mul_le_mul_left (mul_le_of_le_one_left' h4) _).trans hSmall
  have hGeom :
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * (e^r * BX * BY) = A * q^r := by
    dsimp only [A, q]
    rw [pow_add ((4 : ℝ)⁻¹) r 3, pow_succ (B/G), mul_pow, mul_pow]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ ((4 : ℝ)⁻¹)^r * ((4 : ℝ)⁻¹)^3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ ((4 : ℝ)⁻¹)^r),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (B/G)^r),
      ENNReal.ofReal_mul (by positivity : 0 ≤ ((4 : ℝ)⁻¹)^3),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (4 : ℝ)⁻¹), ENNReal.ofReal_pow (by positivity : 0 ≤ B/G)]
    ring
  exact hGeom.trans_le (mul_le_mul_right (pow_le_pow_left' hq r) _)

/-- Sum the order majorants for the area-normalized terminal mixed scalar
under the ordinary-activity smallness condition. -/
theorem p8TerminalScalar_enorm_le_of_selectedOrderBounds
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y : Alg (irDim (packet7InitialRadius D) L))
    (hx : parityMap _ X = X) (hy : parityMap _ Y = Y)
    (hv : nativeReceivingVacuum D g L j ≠ 0)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 < G) (e BX BY : ℝ≥0∞)
    (hSmall : ENNReal.ofReal (B/G) * e ≤ (2 : ℝ≥0∞)⁻¹) :
    let c := packet7InitialRadius D
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let P := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    (∀ r, ‖((L : ℂ)^2)⁻¹ * p8Graph c L C r (n := r+1)
      (Fin.addCases (m := r) (n := 2) (fun _ => V) (fun k => if k = 0 then P X else P Y))
      scalarPart‖ₑ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * (e^r * BX * BY)) →
    ‖((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j Y (X, 0))‖ₑ ≤
      2 * (ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY) := by
  intro c C V P hZero hLog hOrder
  have hSum := (p8Terminal_sum_of_vacuumLog D g L j X Y hx hy hv hZero hLog scalarPart).mul_left
    ((L : ℂ)^2)⁻¹
  let A := ENNReal.ofReal ((4 : ℝ)⁻¹^3 * (B/G)) * BX * BY
  apply hSum.enorm_le_of_bounded (g := fun r => A * ((2 : ℝ≥0∞)⁻¹)^r)
  · have hs : HasSum (fun r => A * ((2 : ℝ≥0∞)⁻¹)^r)
        (∑' r, A * ((2 : ℝ≥0∞)⁻¹)^r) := ENNReal.summable.hasSum
    rwa [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm A 2] at hs
  · intro r
    exact (hOrder r).trans (p8TerminalOrderBudget_le_geometric hB hG hSmall BX BY r)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
