-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumSignedTable
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedVacuumWindingHistory
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumScalarCount
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingPrefix
import Mathlib.Tactic

/-! # Absolute convergence of the two field-free winding series -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The counted majorant bounds each complete vacuum colour before
summing with signs over a retained set of colours
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.vacuumWindingColourTaylorBoundAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    let Λ := C.wideCalc.c₁ / cg
    ∃ βWind c L₀ : ℝ, 0 < c ∧ 0 < L₀ ∧
    ∃ N₀ : Finset CoefficientRgEdge → ℕ,
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βWind ≤ β →
    ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      (v : LiquidHoneycombWeights) (hv : v ∈ W.weights),
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    ∀ (T : RGTorusShape), T ∈ ((FH K hK).slice β).tori →
    ∀ (y : Fin 3 → ℂ) (j : ℕ), C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell j →
    ∀ E : Finset CoefficientRgEdge, N₀ E ≤ T.scale →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let s := infraredScale D.shell j
    let ρ := C.data.C.ρ
    let b := C.reserve.growth.val ^ j * C.reserve.B.val
    let u := ((sourceRGSourceFreeInput D g H V j).normAt C.reserve.κ.val C.reserve.ρ.val s).toReal
    let ε := L₀ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s)) * s
    ∃ factor : ℝ, 0 < factor ∧ dyadicWeight (3 / 4) j * factor ≤ 2 ∧
    let θ := s * ((C.widePoint.val / cg) * factor) / Λ
    ∀ (part : HmsosSampledShellWindingPart) (r m : ℕ) (e : Fin (m + 1) → E)
        (f : SourceRGVacuumColorDatum (r + 1)),
      ‖hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V Q.kernel τ j ρ cg
          part (Subtype.val ∘ e) f‖ ≤
        ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
          sourceRGFixedMarkAllocationRow θ u (fun k => b / C.reserve.R.val ^ k) (r + 1) (m + 1)) := by
  intro C cg Λ
  obtain ⟨βHist, c, L₀, hc, hL₀, N₀, hHist⟩ := h.vacuumWindingHistoryMassAt
  obtain ⟨βInput, hInput⟩ := h.windingInputBudgetsAt
  refine ⟨max βHist βInput, c, L₀, hc, hL₀, N₀, ?_⟩
  intro β hlarge ht hβ ξ hξ v hv Q
  let _ := Q.ord
  intro D g H V T hT y j hFloor E hN Γ τ s ρ b u ε
  have hβHist : βHist ≤ β := (le_max_left _ _).trans ht
  have hβInput : βInput ≤ β := (le_max_right _ _).trans ht
  obtain ⟨factor, hFactor, hArea, hPhys⟩ :=
    hHist β hlarge hβHist hβ ξ hξ v hv T hT y j hFloor E hN
  obtain ⟨_, hProfiles⟩ := hInput β hlarge hβInput hβ ξ hξ v hv j
  refine ⟨factor, hFactor, hArea, ?_⟩
  intro θ part r m e fixed
  let F := SourceRGVacuumColorDatum (r + 1)
  let Hist (f : F) := JetKernelOneStepWickHistories f.family.blackVertex f.family.whiteVertex
  let Alloc := Fin (m + 1) → Fin (r + 1)
  let pins (o : Alloc) := Finset.univ.image o
  let count (o : Alloc) (i : Fin (r + 1)) := Fintype.card {k : Fin (m + 1) // o k = i}
  let mult (o : Alloc) := (∏ i, ((count o i).factorial : ℝ)) / ((m + 1).factorial : ℝ)
  let tuple (o : Alloc) (i : Fin (r + 1)) (k : Fin (count o i)) :=
    (e ((Fintype.equivFin {k : Fin (m + 1) // o k = i}).symm k).val).val
  let cell (o : Alloc) (f : F) (h : Hist f) :=
    let role := jetKernelOneStepInputRole f.selection
      (fun i k => jetKernelOneStepColorRepresentative (f.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let Image := {δ : Fin (r + 1) → Γ // δ (o 0) = 0 ∧ ∀ i ∉ pins o, δ i = 0}
    let atom := hmsosSampledShell_vacuumWindingTaylorHistory Γ D g H V Q.kernel τ j ρ cg
      f h (Subtype.val ∘ e) o
    match part with
    | .principal => ∑' z : X, atom .principal z ⟨0, rfl, fun _ _ => rfl⟩
    | .long => ∑' z : X × Image, atom .long z.1 z.2
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  have hGram : 0 < cg := C.wideCalc.cΓ_pos.trans_le (le_max_right _ _)
  have hΛ : 0 < Λ := div_pos C.wideCalc.c₁_pos hGram
  have hθ : 0 < θ := div_pos (mul_pos hs (mul_pos (div_pos C.widePoint.property hGram) hFactor)) hΛ
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg hL₀.le (Real.exp_nonneg _)) hs.le
  let t := (5 / 4 : ℝ) * (Real.sqrt cg / C.reserve.ρ.val)
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) C.reserve.ρ.property.le)
  have ht' : 4 * t ≤ 1 / 4 := by
    have hρ : C.data.C.ρ ≤ C.reserve.ρ.val := by
      linarith only [C.reserve_degree, C.data.C.rho_ge_one]
    have hFrame := div_le_div_of_nonneg_left (Real.sqrt_nonneg C.data.C.cΓ)
      (zero_lt_one.trans_le C.data.C.rho_ge_one) hρ
    have hWide : 4 * (Real.sqrt C.wideCalc.cΓ / C.reserve.ρ.val) ≤ 0.09 := by
      rw [← C.wideRho_eq]
      exact C.wideCalc.gram_reserve
    dsimp only [t, cg]
    rcases le_total C.data.C.cΓ C.wideCalc.cΓ with h | h
    · rw [max_eq_right h]
      linarith only [hWide]
    · rw [max_eq_left h]
      linarith only [hFrame, C.data.C.gram_reserve]
  let inc (o : Alloc) (i : Fin (r + 1)) (n : ℕ) (color : Fin (n + 2) → Bool) :=
    let mask := jetKernelOneStepWordColorMask color
    let U := sourceRGSourceFreeInput D g H V j
    let κWide := C.reserve.κ.val
    let ρWide := C.reserve.ρ.val
    let cap := if count o i = 0 then (U.maskedDegreeNorm κWide s n mask).toReal
      else (∑' z, sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κWide mask (tuple o i) z) /
        ((n + 2).factorial : ℝ)
    (if count o i = 0 then (s ^ 2)⁻¹ else s⁻¹) * ρWide ^ (n + 2) *
      (Real.sqrt s) ^ (n + 2) * cap
  have hIn (o : Alloc) (i : Fin (r + 1)) := (hProfiles (tuple o i)).2
  have hMarked (o : Alloc) (i : Fin (r + 1)) : count o i ≠ 0 ↔ i ∈ pins o := by
    rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
    constructor
    · rintro ⟨⟨k, hk⟩⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    · intro hi
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
      exact ⟨⟨k, hk⟩⟩
  have hCell (f : F) (h : Hist f) (o : Alloc) : ‖cell o f h‖ ≤
      (ε * θ ^ ((pins o).card - 1) * (Λ ^ r / ((r + 1).factorial : ℝ)) *
        (∏ i, t ^ (f.degree i + 2))) * ∏ i, inc o i (f.degree i) (f.color i) := by
    let physicalInput (i : Fin (r + 1)) :=
      (if i ∈ pins o then s⁻¹ else (s ^ 2)⁻¹) * C.reserve.ρ.val ^ (f.degree i + 2) *
            (Real.sqrt s) ^ (f.degree i + 2) *
          (if i ∈ pins o then
            (∑' z, sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j C.reserve.κ.val
              (jetKernelOneStepWordColorMask (f.color i)) (tuple o i) z) / ((f.degree i + 2).factorial : ℝ)
          else ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm C.reserve.κ.val s (f.degree i)
            (jetKernelOneStepWordColorMask (f.color i))).toReal)
    have hInEq (i : Fin (r + 1)) : physicalInput i = inc o i (f.degree i) (f.color i) := by
      by_cases hi : i ∈ pins o
      · simp only [physicalInput, inc, ite_eq_left hi, ite_eq_right ((hMarked o i).2 hi)]
      · simp only [physicalInput, inc, ite_eq_right hi, ite_eq_left (not_not.mp (mt (hMarked o i).mp hi))]
    refine (hPhys f h e o part).trans_eq ?_
    change ε * (Λ ^ r / ((r + 1).factorial : ℝ)) * (∏ i, t ^ (f.degree i + 2)) *
        θ ^ ((pins o).card - 1) * (∏ i, physicalInput i) = _
    rw [Finset.prod_congr rfl (fun i _ => hInEq i)]
    ac_rfl
  let major (o : Alloc) (f : F) := ∑ h, ‖cell o f h‖
  have hMajor (o : Alloc) :
      Summable (major o) ∧
      (∑' f, major o f) ≤
        (ε * θ ^ ((pins o).card - 1)) * sampledOmitted_countedArityFactor (r + 1) Λ *
          ∏ i, if i ∈ pins o then b / C.reserve.R.val ^ (count o i) else u := by
    have hh := hmsosSampledShell_vacuumScalarMass_le_of_profiles r hΛ.le ht ht'
      (mul_nonneg hε (pow_nonneg hθ.le _))
      (inc o) (fun i => (hIn o i).1) (fun i => (hIn o i).2.1) (fun f h => ‖cell o f h‖)
      (fun _ _ => norm_nonneg _) (fun f h => hCell f h o)
    refine ⟨hh.1, hh.2.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · apply Finset.prod_le_prod₀
      · intro i _
        exact tsum_nonneg fun n => Finset.sum_nonneg fun c _ => (hIn o i).1 n c
      · intro i _
        by_cases hi : i ∈ pins o
        · simpa only [inc, ite_eq_left hi, ite_eq_right ((hMarked o i).2 hi)] using (hIn o i).2.2
        · simpa only [inc, ite_eq_right hi, ite_eq_left ((not_not.mp (mt (hMarked o i).mp hi)))] using
            (hIn o i).2.2
    · unfold sampledOmitted_countedArityFactor
      split_ifs <;> positivity
  have hmult (o : Alloc) : 0 ≤ mult o := by dsimp only [mult]; positivity
  let mass (f : F) := ∑ o, mult o * major o f
  have hMass : Summable mass := summable_sum fun o _ => (hMajor o).1.mul_left (mult o)
  have hRow : ‖hmsosSampledShell_vacuumWindingTaylorColour Γ D g H V Q.kernel τ j ρ cg
      part (Subtype.val ∘ e) fixed‖ ≤ mass fixed := by
    unfold hmsosSampledShell_vacuumWindingTaylorColour
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
    have hCoeff :
        (∏ i : Fin (r + 1), (((count o i).factorial : ℕ) : ℂ)) / ((m + 1).factorial : ℂ) =
          (mult o : ℂ) := by push_cast [mult]; rfl
    change ‖∑ h : Hist fixed,
      ((∏ i : Fin (r + 1), (((count o i).factorial : ℕ) : ℂ)) / ((m + 1).factorial : ℂ)) *
        cell o fixed h‖ ≤ mult o * major o fixed
    simp only [hCoeff]
    rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hmult o)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hmult o)
  refine hRow.trans ((hMass.le_tsum fixed (fun t _ => Finset.sum_nonneg fun o _ =>
    mul_nonneg (hmult o) (Finset.sum_nonneg fun h _ => norm_nonneg (cell o t h)))).trans ?_)
  simp only [mass, Summable.tsum_finsetSum (fun o _ => (hMajor o).1.mul_left (mult o)), tsum_mul_left]
  simp only [sourceRGFixedMarkAllocationRow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  exact (mul_le_mul_of_nonneg_left (hMajor o).2 (hmult o)).trans_eq (by
    change _ = ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
      (mult o * θ ^ ((pins o).card - 1) *
        ∏ i, if i ∈ pins o then b / C.reserve.R.val ^ (count o i) else u))
    ac_rfl)

/-- The signed colour readouts of both winding contributions are
separately absolutely summable on the comparison disc. This uses
the counted absolute allocation majorant before any cancellation. -/
theorem HmsosFiniteSourceCertificate.vacuumWindingColourTaylorSummabilityAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ βWind : ℝ, ∃ Nwind : Finset CoefficientRgEdge → ℕ,
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βWind ≤ β →
    ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (w : LiquidHoneycombWeights)
      (hw : w ∈ W.weights),
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    letI := Q.ord
    let D := Q.cutoff
    ∀ (T : RGTorusShape), T ∈ ((FH K hK).slice β).tori →
    ∀ (y : Fin 3 → ℂ) (j : ℕ),
      C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell j →
    ∀ (E : Finset CoefficientRgEdge), Nwind E ≤ T.scale →
    ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ B.r E →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    ∀ (part : HmsosSampledShellWindingPart) (r : ℕ) (f : SourceRGVacuumColorDatum (r + 1)),
      Summable (fun m : ℕ => ‖∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
        hmsosSampledShell_vacuumWindingTaylorColour Γ D Q.matched.normalizedShells
          Q.matched.prescribedHistory Q.matched.initialInteraction Q.kernel τ j C.data.C.ρ cg
          part (Subtype.val ∘ e) f‖) := by
  obtain ⟨βHist, c, L₀, _, hL₀, Nwind, hHist⟩ := h.vacuumWindingColourTaylorBoundAt
  obtain ⟨βArity, hArity⟩ := h.windingArityAt
  refine ⟨max βHist βArity, Nwind, ?_⟩
  intro β hlarge ht hβ ξ hξ w hw C Q
  let _ := Q.ord
  intro D T hT y j hFloor E hN A hA Γ τ cg part r f
  let s := infraredScale D.shell j
  let b := C.reserve.growth.val ^ j * C.reserve.B.val
  let Λ := C.wideCalc.c₁ / cg
  let u := ((sourceRGSourceFreeInput D Q.matched.normalizedShells
    Q.matched.prescribedHistory Q.matched.initialInteraction j).normAt
      C.reserve.κ.val C.reserve.ρ.val s).toReal
  let ε := L₀ * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s)) * s
  obtain ⟨factor, hFactor, hArea, hCount⟩ :=
    hHist β hlarge ((le_max_left βHist βArity).trans ht) hβ ξ hξ w hw T hT y j hFloor E hN
  obtain ⟨_, _, hSmall⟩ := hArity β hlarge ((le_max_right βHist βArity).trans ht) hβ ξ hξ w hw j
  let θ := s * ((C.widePoint.val / cg) * factor) / Λ
  let radius : ℝ := C.reserve.radius E
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  have hGram : 0 < cg := C.wideCalc.cΓ_pos.trans_le (le_max_right _ _)
  have hΛ : 0 < Λ := div_pos C.wideCalc.c₁_pos hGram
  have hθ : 0 < θ := div_pos (mul_pos hs (mul_pos (div_pos C.widePoint.property hGram) hFactor)) hΛ
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg C.reserve.growth.property.le _) C.reserve.B.property.le
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg hL₀.le (Real.exp_nonneg _)) hs.le
  have hPacked : (Fintype.card E : ℝ) * radius ≤ C.reserve.R.val / 2 := by
    simpa using C.reserve.packed E
  have hRadius := (C.point β hlarge hβ ξ hξ w hw).2.2.2.2.1 E
  have hEntry (e : E) : ‖A e‖ ≤ radius := (norm_le_pi_norm A e).trans (hA.trans hRadius.le)
  let coef {m : ℕ} (e : Fin (m + 1) → E) :=
    hmsosSampledShell_vacuumWindingTaylorColour Γ D Q.matched.normalizedShells Q.matched.prescribedHistory
      Q.matched.initialInteraction Q.kernel τ j C.data.C.ρ cg part (Subtype.val ∘ e) f
  let mass (m : ℕ) (e : Fin m → E) (i : Σ _ : ℕ, Unit) :=
    match m with
    | 0 => 0
    | k + 1 => if i.1 = r then ‖coef (m := k) e‖ else 0
  have hNonneg (m : ℕ) (e : Fin m → E) (i : Σ _ : ℕ, Unit) : 0 ≤ mass m e i := by
    cases m with
    | zero => exact le_rfl
    | succ m => exact ite_nonneg (norm_nonneg _) le_rfl
  obtain ⟨hMass, _⟩ := sampledOmitted_wickSupport_le_of_allocation
    ENNReal.toReal_nonneg hθ hΛ.le hb C.reserve.R.property (show 0 ≤ radius from NNReal.coe_nonneg _)
    hPacked hε (hSmall factor hFactor.le hArea) mass hNonneg (by
      intro k m e
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]
      rw [Fintype.sum_unique]
      by_cases hk : k = r
      · subst k
        simpa only [mass, ite_true] using hCount part r m e f
      · simp only [mass, ite_eq_right hk]
        refine mul_nonneg hε (mul_nonneg ?_ ?_)
        · unfold sampledOmitted_countedArityFactor
          split_ifs <;> positivity
        · unfold sourceRGFixedMarkAllocationRow
          refine Finset.sum_nonneg fun o _ => mul_nonneg (mul_nonneg (by positivity)
            (pow_nonneg hθ.le _)) (Finset.prod_nonneg fun i _ => ?_)
          split_ifs
          · exact div_nonneg hb (pow_nonneg C.reserve.R.property.le _)
          · exact ENNReal.toReal_nonneg)
  let i (m : ℕ) : (Σ _ : ℕ, Unit) × ℕ := (⟨r, ()⟩, m)
  have hι : Function.Injective i := fun _ _ hh => congrArg Prod.snd hh
  have hSummable : Summable (fun m : ℕ =>
      (∑ e : Fin (m + 1) → E, ‖coef e‖) * radius ^ (m + 1)) := by
    refine (hMass.comp_injective hι).congr (fun m => ?_)
    show (∑ e, mass (m + 1) e ⟨r, ()⟩) * radius ^ (m + 1) = _
    simp only [mass, ite_true]
  refine hSummable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  rw [norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (A (e i)))
      (fun i _ => hEntry (e i))

end TiltedIsing.Impl.Transfer

end
