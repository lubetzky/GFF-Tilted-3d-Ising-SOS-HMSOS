-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeAssembly
public import TiltedIsing.Impl.RG.CriticalFlowNativeSampledReserve
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # The Gram reserve `20 √cg ≤ ρw` of the native winding, in the order of choices

The native winding summability (`nativeWindingColour_summable`) and the assembly
`twoSlotDiag_eq_retained_add_winding_of_nativeBounds` carry the premise
`4 · (5/4) · (√cg / ρw) ≤ 1/4`, the native counterpart of the certificate field
`gram_reserve`, for every Gram normalization `cg` above the threshold
`cMin = nativeWindingGramThreshold S T.native j c₁ cΓ`. This file shows that the premise is
satisfiable in the canonical order of choices (as in `jetFlow_choose_calculus_constants`):

1. the Gram constant first: `cΓ' := lastMode_physicalShellGramCost H I cstar c₁ cΓ`, from the
   shape bound `H`, the inverse bound `I`, the stop `cstar` and the shell constants `c₁, cΓ`;
2. then the calculus constants `C` with `C.cΓ = cΓ'` (any weight `κ ≤ c`); their record field
   `C.gram_reserve` gives `20 √C.cΓ ≤ C.ρ`; the cold threshold `d₀` of
   `sourceFreeInput_finiteAt_of_coldMatch` comes after `C` and gives the winding profile `hUw`
   at `C.κ, C.ρ`;
3. on every torus `S`, cutoff `D` and shell `k` with `‖S‖ ≤ H`, `‖D⁻¹‖ ≤ I` and
   `cstar ≤ S.scale · s_k` (the shells through the stop), the winding threshold at Gram constant
   `C.cΓ` is `C.cΓ` itself (`nativeWindingGramThreshold_eq_of_cost_le`), so `cg := C.cΓ` is
   admissible and the premise holds at `ρw := C.ρ`.

`twoSlotDiag_eq_retained_add_winding_of_calculusConstants` is the assembly with this
choice made: no Gram premise and no existential threshold remain.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- The common physical Gram cost is monotone in the shape and inverse bounds and antitone in
the stop. -/
theorem lastMode_physicalShellGramCost_mono {H H' I I' cstar cstar' c₁ cΓ : ℝ}
    (hH : 0 < H) (hHH : H ≤ H') (hI : 0 ≤ I) (hII : I ≤ I') (hc : 0 < cstar')
    (hcc : cstar' ≤ cstar) (hc₁ : 0 ≤ c₁) :
    lastMode_physicalShellGramCost H I cstar c₁ cΓ ≤
      lastMode_physicalShellGramCost H' I' cstar' c₁ cΓ := by
  have hH' : 0 < H' := hH.trans_le hHH
  have hb (h : ℝ) (hh : 0 < h) : 4 / ((4 * h)⁻¹) ^ 2 = 4 * (4 * h) ^ 2 := by
    field_simp
  unfold lastMode_physicalShellGramCost
  simp only [hb H hH, hb H' hH']
  refine max_le_max le_rfl ?_
  have hinv : cstar⁻¹ ≤ cstar'⁻¹ := inv_anti₀ hc hcc
  have hcs : 0 ≤ cstar⁻¹ := inv_nonneg.mpr (hc.le.trans hcc)
  gcongr

/-- The common physical Gram cost does not grow when evaluated at itself. -/
theorem lastMode_physicalShellGramCost_idem (H I cstar c₁ cΓ : ℝ) :
    lastMode_physicalShellGramCost H I cstar c₁ (lastMode_physicalShellGramCost H I cstar c₁ cΓ) =
      lastMode_physicalShellGramCost H I cstar c₁ cΓ := by
  unfold lastMode_physicalShellGramCost
  simp only [max_assoc, max_self]

/-- **The winding Gram threshold is bounded through the stop.** On a torus of shape at most
`H`, a cutoff with inverse at most `I` and a shell `k` through the stop `cstar`, the threshold of
`windingQuotientGram_of_shellBounds` is at most the common cost at `H, I, cstar`. -/
theorem nativeWindingGramThreshold_le (S : RGTorusShape) (D : AdaptedInfraredCutoffData)
    (k : ℕ) {H I cstar c₁ cΓ : ℝ} (hH : 1 ≤ H) (hS : rgTorusShapeNorm S ≤ H)
    (hI : 1 ≤ I) (hD : ‖jetAdaptedMomentumInverse D‖ ≤ I) (hc : 0 < cstar)
    (hStop : cstar ≤ (S.scale : ℝ) * infraredScale D.shell k) (hc₁ : 0 ≤ c₁) :
    nativeWindingGramThreshold S D k c₁ cΓ ≤ lastMode_physicalShellGramCost H I cstar c₁ cΓ :=
  lastMode_physicalShellGramCost_mono (zero_lt_one.trans_le (le_max_left _ _)) (max_le hH hS)
    (zero_le_one.trans (le_max_left _ _)) (max_le hI hD) hc hStop hc₁

/-- **The winding threshold is the Gram constant itself** once the Gram constant dominates the
common cost at `H, I, cstar` (for instance `cΓ = lastMode_physicalShellGramCost H I cstar c₁ c`,
by `lastMode_physicalShellGramCost_idem`), on every torus, cutoff and shell through the stop. -/
theorem nativeWindingGramThreshold_eq_of_cost_le (S : RGTorusShape)
    (D : AdaptedInfraredCutoffData) (k : ℕ) {H I cstar c₁ cΓ : ℝ} (hH : 1 ≤ H)
    (hS : rgTorusShapeNorm S ≤ H) (hI : 1 ≤ I) (hD : ‖jetAdaptedMomentumInverse D‖ ≤ I)
    (hc : 0 < cstar) (hStop : cstar ≤ (S.scale : ℝ) * infraredScale D.shell k) (hc₁ : 0 ≤ c₁)
    (hCost : lastMode_physicalShellGramCost H I cstar c₁ cΓ ≤ cΓ) :
    nativeWindingGramThreshold S D k c₁ cΓ = cΓ :=
  le_antisymm ((nativeWindingGramThreshold_le S D k hH hS hI hD hc hStop hc₁).trans hCost)
    (le_max_left _ _)

/-- **The family shape constant bounds every torus of every admissible slice.** The torus
satisfies `T ∈ (F.slice β).tori` with `β ∈ (F.slice β).betaRange`; the shape bound `Hs` of the
native winding may be taken to be `max 1 F.shapeConstant`, which precedes `β`. -/
theorem rgTorusShapeNorm_le_familyShape {Ξ : Type} [TopologicalSpace Ξ]
    (D : TemperatureIndexedFamily Ξ) {β : ℝ} (hβ : β ∈ (D.slice β).betaRange)
    {S : RGTorusShape} (hS : S ∈ (D.slice β).tori) :
    rgTorusShapeNorm S ≤ max 1 D.shapeConstant :=
  (((D.slice β).bounded_shape S hS).trans (D.shapeConstant_bound β hβ)).trans (le_max_right _ _)

/-- The record field `gram_reserve` of the calculus constants is the native winding premise. -/
theorem JetFlowConstants.windingGramReserve (C : JetFlowConstants) :
    4 * ((5 / 4 : ℝ) * (Real.sqrt C.cΓ / C.ρ)) ≤ 1 / 4 := by
  have h := C.gram_reserve
  have h0 : 0 ≤ Real.sqrt C.cΓ / C.ρ :=
    div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans C.rho_ge_one)
  norm_num at h ⊢
  linarith

/-- **The Gram reserve is satisfiable in the order of choices.** There is a weight bound `c`
such that, for every weight `κ ≤ c`, shell constants `c₁, cΓ`, shape bound `H`, inverse bound
`I` and stop `cstar` (chosen in this order, before any trajectory or torus), the calculus
constants `C` exist with Gram constant `C.cΓ = lastMode_physicalShellGramCost H I cstar c₁ cΓ`
(chosen first), weight `C.ρ` (chosen after it) satisfying the winding premise at `cg = C.cΓ`,
and the winding threshold equal to `C.cΓ` on every torus, cutoff and shell through the stop. -/
theorem nativeGramReserve_satisfiable :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ c →
      ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ → ∀ H I cstar : ℝ, 1 ≤ H → 1 ≤ I → 0 < cstar →
      ∃ C : JetFlowConstants, C.κ = κ.val ∧ C.c₁ = c₁ ∧
        C.cΓ = lastMode_physicalShellGramCost H I cstar c₁ cΓ ∧ cΓ ≤ C.cΓ ∧
        @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
        4 * ((5 / 4 : ℝ) * (Real.sqrt C.cΓ / C.ρ)) ≤ 1 / 4 ∧
        ∀ (S : RGTorusShape) (D : AdaptedInfraredCutoffData) (k : ℕ),
          rgTorusShapeNorm S ≤ H → ‖jetAdaptedMomentumInverse D‖ ≤ I →
          cstar ≤ (S.scale : ℝ) * infraredScale D.shell k →
          nativeWindingGramThreshold S D k c₁ C.cΓ = C.cΓ := by
  obtain ⟨c, hc, hChoose⟩ := @jetFlow_choose_calculus_constants lastMode_commonF54SamplingKernel
  refine ⟨c, hc, fun κ hκ c₁ cΓ hc₁ hcΓ H I cstar hH hI hcstar => ?_⟩
  let cΓ' := lastMode_physicalShellGramCost H I cstar c₁ cΓ
  have hcΓ' : cΓ ≤ cΓ' := le_max_left _ _
  obtain ⟨C, hCκ, hC₁, hCΓ, hCalc⟩ := hChoose κ hκ c₁ cΓ' hc₁ (hcΓ.trans_le hcΓ')
  refine ⟨C, hCκ, hC₁, hCΓ, hCΓ ▸ hcΓ', hCalc, C.windingGramReserve, ?_⟩
  intro S D k hS hD hStop
  refine nativeWindingGramThreshold_eq_of_cost_le S D k hH hS hI hD hcstar hStop hc₁.le ?_
  rw [hCΓ]
  exact (lastMode_physicalShellGramCost_idem H I cstar c₁ cΓ).le

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Dimers Lozenge Grassmann Packet3
open scoped Classical NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Diagonal two-slot hybrid at the calculus constants.** The assembly
`twoSlotDiag_eq_retained_add_winding_of_nativeBounds` with the Gram choice made: the word
budget and the winding profile at the calculus weights `C.κ, C.ρ`, the shell bound at the Gram
constant `C.cΓ`, which dominates the common cost at the family shape bound `Hs`, the inverse
bound `I` and the stop `cstar`, and the shell `j` through the stop. The Gram normalization is
`cg = C.cΓ`; no Gram premise remains. -/
theorem twoSlotDiag_eq_retained_add_winding_of_calculusConstants
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (S : RGTorusShape) {Hs : ℝ} (hHs : 1 ≤ Hs) (hS : rgTorusShapeNorm S ≤ Hs)
    (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    (C : JetFlowConstants) {I cstar : ℝ} (hI : 1 ≤ I)
    (hInv : ‖jetAdaptedMomentumInverse T.native‖ ≤ I) (hcstar : 0 < cstar)
    (hStop : cstar ≤ (S.scale : ℝ) * infraredScale T.native.shell j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {Rw : ℝ} (hRw : 0 < Rw)
    (radius : Finset CoefficientRgEdge → ℝ≥0) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ Rw / 2) (b : ℕ → ℝ)
    (hAll : ∀ j, (∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun t => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField (F := E) j t n α x) p 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * Rw ^ m ≤ b j)
    (hUw : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      C.κ C.ρ (infraredScale T.native.shell j))
    {K c₁ Cp : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hCp : 0 < Cp)
    (hCost : lastMode_physicalShellGramCost Hs I cstar c₁ C.cΓ ≤ C.cΓ)
    (hShell : SourceRGShellBounds T.native j K c₁ C.cΓ (T.shells j))
    (hPoint : ∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
          Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order)))
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κa ρa Cint Cgram Cpoint : ℝ} (hρa : 0 < ρa) (hCpoint : 0 ≤ Cpoint)
    (Gc : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κa
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κa (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hUa : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κa ρa (infraredScale T.native.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ f m, 0 ≤ B f m)
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρa)
    {Cmark Ra damp : ℝ} (hCmark : 0 ≤ Cmark) (hRa : 0 ≤ Ra) (hdamp : 0 < damp)
    (hdamp₁ : damp ≤ 1)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^ (n + 2) *
        B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ (Cmark * damp) * Ra ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κa ρa
        (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
    (hCap : ∀ f l (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l)
    (hInput : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0)
    (hFix : T.RunningVacuumFixedMarkBudget j κa Bfix) :
    ∀ (E : Finset CoefficientRgEdge), nativeWindingThreshold Hs E ≤ S.scale →
    ∀ {n : ℕ} (_site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice S))
      (rad : ℝ≥0), 0 < rad → rad ≤ radius E →
      4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * Ra * (E.card : ℝ) * rad < 1 →
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ < rad →
    let Γ := torusFirstStepModePeriodLattice S
    let τ := G.flavorTwist T.native
    let coef := hmsosSampledShell_seedWindingTaylorCoefficient Γ T.native T.shells
      T.prescription T.compensated T.seed τ j ρ C.cΓ
    let read (part : HmsosSampledShellWindingPart) (r : ℕ) :=
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef part G.modes (Subtype.val ∘ e) r
    T.twoSlotDiag G j X =
      ∑' r, (T.nativeRetainedVacuumOrder G j X r + read .principal r + read .long r) := by
  obtain ⟨cMin, hcMinEq, -, hAssembly⟩ :=
    T.twoSlotDiag_eq_retained_add_winding_of_nativeBounds hM S hHs hS G j hκ hρ hV
      C.κ_pos (zero_lt_one.trans_le C.rho_ge_one) hRw radius hr hPack b hAll hUw hK hc₁ C.cΓ_pos
      hCp hI hInv hcstar hStop hShell hPoint σ hσ hMarkedNorm hρa hCpoint Gc hpoint hUa B hB Bfix hOrdinary hCmark
      hRa hdamp hdamp₁ hDegree hSmall hCap hInput hFix
  have hcMin : cMin ≤ C.cΓ := hcMinEq ▸ hCost
  exact hAssembly C.cΓ hcMin C.windingGramReserve

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

