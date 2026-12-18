-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeWindingHistory
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSeed
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSeriesBudget
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumScalarCount
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedImageBudget
import Mathlib.Tactic

/-! # Native winding colours: input profiles, colour bound, summability (hWind)

Port of `HmsosFiniteSourceCertificate.windingInputBudgetsAt`,
`vacuumWindingColourTaylorBoundAt` and `vacuumWindingColourTaylorSummabilityAt`
(`HmsosCanonicalSampledCertifiedWindingInputs.lean`,
`HmsosCanonicalSampledVacuumWindingTaylorSummability.lean`) to the native seed `T.seed`.

* `nativeWindingInputProfile_of_wordBudget`: the certificate field `windingInputBudgetsAt`,
  from the native word budget (`∑' runningSourceWordRow · R ^ m ≤ B`, the form produced by
  `runningSourceFieldDifference_allScales_of_seed_and_shellBudgets`) and `U.FiniteAt`.
* `nativeWindingColour_le`: the colour bound, from `nativeWindingHistoryMass_le`.
* `nativeWindingColour_summable`: `hWind`, at fixed arity `r + 1`, via
  `sourceAllocation_fixedMark_tsum_of_summable` (no arity smallness needed), under
  `card E · ‖X‖ < R`.

The torus size threshold enters as `nativeWindingThreshold Hs E ≤ S.scale`; it depends only on
the shape bound `Hs` and the source set `E`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Dimers Lozenge
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The torus size threshold of the winding estimate: above it, the source positions of `E` are
within `(4 Hs)⁻¹ · N / (2√2)` of each other. It depends only on `Hs` and `E`. -/
@[expose] noncomputable def nativeWindingThreshold (Hs : ℝ) (E : Finset CoefficientRgEdge) : ℕ :=
  if h : 0 < (4 * Hs)⁻¹ then
    Classical.choose (hmsosSampledShell_sourcePositions_close_of_size _ h E)
  else 0

theorem sourcePositions_close_of_nativeWindingThreshold {Hs : ℝ} (hHs : 1 ≤ Hs)
    (E : Finset CoefficientRgEdge) {N : ℝ} (hN : (nativeWindingThreshold Hs E : ℝ) ≤ N) :
    ∀ e e' : E, ‖rgIntegerDisplacement
        (selectedPatchFourierCoord e.val.1 - selectedPatchFourierCoord e'.val.1)‖ ≤
      (4 * Hs)⁻¹ * N / (2 * Real.sqrt 2) := by
  have h : 0 < (4 * Hs)⁻¹ := inv_pos.mpr (by linarith only [hHs])
  have hEq : nativeWindingThreshold Hs E =
      Classical.choose (hmsosSampledShell_sourcePositions_close_of_size _ h E) := by
    unfold nativeWindingThreshold
    rw [dite_eq_left h]
  rw [hEq] at hN
  exact Classical.choose_spec (hmsosSampledShell_sourcePositions_close_of_size _ h E) N hN

/-- **Native winding input profiles** (counterpart of the certificate field
`windingInputBudgetsAt`): from `U.FiniteAt κ ρ s` and the native word budget at the same
weights. -/
theorem nativeWindingInputProfile_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {κ ρ R B : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    (hWordB : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let s := infraredScale T.native.shell j
    let marked (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop) :=
      T.runningSourceFixedRow j κ mask e
    let cap (n : ℕ) (c : Fin (n + 2) → Bool) :=
      let mask := jetKernelOneStepWordColorMask c
      if m = 0 then (U.maskedDegreeNorm κ s n mask).toReal
      else (∑' z, marked n mask z) / ((n + 2).factorial : ℝ)
    let profile (n : ℕ) (c : Fin (n + 2) → Bool) :=
      (if m = 0 then (s ^ 2)⁻¹ else s⁻¹) * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) * cap n c
    (m ≠ 0 → ∀ n mask, Summable (marked n mask)) ∧
    (∀ n c, 0 ≤ profile n c) ∧
    Summable (fun n => ∑ c, profile n c) ∧
    (∑' n, ∑ c, profile n c) ≤ if m = 0 then (U.normAt κ ρ s).toReal else B / R ^ m := by
  intro U s marked cap profile
  have hs : 0 < s := div_pos T.native.shell.dStar.property (pow_pos zero_lt_two j)
  have hU : U.FiniteAt κ ρ s := hU
  have hMarked₀ (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop)
      (z : Fin (n + 2) → JetLeg × (ℤ × ℤ)) : 0 ≤ marked n mask z :=
    T.runningSourceFixedRow_nonneg j κ mask e z
  have hDeg := T.runningSourceFixedWordMass_eq_degreeRows j κ hρ e
  have hAll (hm : m ≠ 0) (n : ℕ) :
      Summable (T.runningSourceFixedRow j κ (n := n + 2) (fun _ => True) e) :=
    (hDeg.1.mp (hWordB hm e).1).1 ⟨n + 2, by omega⟩
  have hLe (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop) (z : Fin (n + 2) → JetLeg × (ℤ × ℤ)) :
      marked n mask z ≤ T.runningSourceFixedRow j κ (n := n + 2) (fun _ => True) e z := by
    by_cases h : mask (fun k => (z k).1)
    · have h1 : marked n mask z = T.runningSourceFixedRow j κ (n := n + 2) (fun _ => True) e z := by
        simp only [marked, runningSourceFixedRow, ite_eq_left h, ite_true]
      exact h1.le
    · have h0 : marked n mask z = 0 := by
        simp only [marked, runningSourceFixedRow, ite_eq_right h]
      rw [h0]
      exact T.runningSourceFixedRow_nonneg j κ _ e z
  have hProfile₀ (n : ℕ) (c : Fin (n + 2) → Bool) : 0 ≤ profile n c := by
    unfold profile cap
    apply mul_nonneg (by split_ifs <;> positivity)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact div_nonneg (tsum_nonneg (hMarked₀ n _)) (by positivity)
  refine ⟨fun hm n mask => (hAll hm n).of_nonneg_of_le (hMarked₀ n mask) (hLe n mask),
    hProfile₀, ?_⟩
  by_cases hm : m = 0
  · have hRow (n : ℕ) : (∑ c, profile n c) = U.oneStepInputDegreeMass κ ρ s (n + 2) := by
      dsimp only [profile, cap]
      simp only [ite_eq_left hm, ← Finset.mul_sum, hU.sum_wordColorMask_toReal hρ hs]
      rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hp : s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) = (s ^ 2)⁻¹ * (Real.sqrt s) ^ (n + 2) := by
        rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
        ring
      push_cast at hp
      rw [hp]
      ring
    have hS := hU.oneStepInputDegreeMass_summable
    refine ⟨((summable_nat_add_iff 2).mpr hS).congr (fun n => (hRow n).symm), ?_⟩
    rw [ite_eq_left hm, ← hU.tsum_oneStepInputDegreeMass, tsum_congr hRow]
    exact tsum_comp_le_tsum_of_inj hS (U.oneStepInputDegreeMass_nonneg κ ρ s)
      (fun _ _ hn => Nat.add_right_cancel hn)
  · have hRow (n : ℕ) : (∑ c, profile n c) =
        s⁻¹ * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) *
          ((∑' z, marked n (fun _ => True) z) / ((n + 2).factorial : ℝ)) := by
      dsimp only [profile, cap]
      simp only [ite_eq_right hm, ← Finset.mul_sum]
      rw [(T.runningSourceFixedRow_colorSum_of_summable j κ e (hAll hm n)).2]
    let shift : ℕ ≃ {n : ℕ // 2 ≤ n} :=
      { toFun := fun n => ⟨n + 2, by omega⟩
        invFun := fun n => n.val - 2
        left_inv := fun n => Nat.add_sub_cancel n 2
        right_inv := fun n => Subtype.ext (Nat.sub_add_cancel n.property) }
    obtain ⟨hW, hWle⟩ := hWordB hm e
    have hMass := (hDeg.1.mp hW).2
    have hEq := hDeg.2 hW
    refine ⟨(shift.summable_iff.mpr hMass).congr (fun n => (hRow n).symm), ?_⟩
    have hT : (∑' n : ℕ, s⁻¹ * ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) *
        ((∑' z, marked n (fun _ => True) z) / ((n + 2).factorial : ℝ))) =
          ∑' z, T.runningSourceWordRow j κ ρ e z :=
      (shift.tsum_eq _).trans hEq.symm
    rw [ite_eq_right hm, tsum_congr hRow, hT, le_div_iff₀ (pow_pos hR m)]
    exact hWle

/-- From the word budget, the hypothesis `hWord` of `nativeWindingHistoryMass_le`. -/
theorem runningSourceFixedRow_summable_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {κ ρ R B : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    (hWordB : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B)
    {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (hf : 2 ≤ f) (hm : m ≠ 0) : Summable (T.runningSourceFixedRow j κ mask e) := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by omega⟩
  exact (T.nativeWindingInputProfile_of_wordBudget j hρ hR hU hWordB e).1 hm n mask

/-- **Native winding colour bound, uniform constants** (port of
`vacuumWindingColourTaylorBoundAt`): the counted majorant of one complete signed winding colour
on the native seed. The Gram threshold and `L₀, c₀, factor` are chosen from the shape bound `Hs`,
the shell constants, the profile weights, the inverse bound `I` and the stop `lo`, before the
trajectory, the torus `S` and the shell `j`; the bound holds on every shell through the stop.
The relation `4 t ≤ 1/4` between the Gram constant and the profile weight is the counterpart of
the certificate fields `gram_reserve`/`wideCalc.gram_reserve`. -/
theorem nativeWindingColour_le {Hs : ℝ} (hHs : 1 ≤ Hs)
    {K c₁ cΓ κW ρW RW BW I lo : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hκW : 0 < κW) (hρW : 0 < ρW) (hRW : 0 < RW) (hI : 1 ≤ I) (hlo : 0 < lo) :
    ∃ cMin : ℝ, cMin = lastMode_physicalShellGramCost Hs I lo c₁ cΓ ∧ cΓ ≤ cMin ∧
    ∀ cg : ℝ, cMin ≤ cg →
    4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρW)) ≤ 1 / 4 →
    let Λ := c₁ / cg
    ∃ L₀ c₀ factor : ℝ, 0 < L₀ ∧ 0 < c₀ ∧ 0 < factor ∧
    ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
      (S : RGTorusShape), rgTorusShapeNorm S ≤ Hs →
      ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (ψ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖ψ z‖ = 1) →
    ∀ (j : ℕ) {Cp ρ : ℝ}, 0 < Cp → 0 < ρ →
      lo ≤ (S.scale : ℝ) * infraredScale T.native.shell j →
      SourceRGShellBounds T.native j K c₁ cΓ (T.shells j) →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
            Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) →
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
        κW ρW (infraredScale T.native.shell j) →
      (∀ (f : ℕ) (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (z : Fin f → ℤ × ℤ),
        AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j A f α z) 0) →
      (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j κW ρW e) ∧
        (∑' z, T.runningSourceWordRow j κW ρW e z) * RW ^ m ≤ BW) →
    let s := infraredScale T.native.shell j
    let N : ℝ := S.scale
    let u := ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
      κW ρW s).toReal
    let θ := s * ((Cp / cg) * factor) / Λ
    let ε := L₀ * Real.exp (-c₀ * Real.sqrt (N * s)) * s
    ∀ (E : Finset CoefficientRgEdge), nativeWindingThreshold Hs E ≤ S.scale →
    let Γ := torusFirstStepModePeriodLattice S
    let τ := finiteVolumeBBFFlavorTwist T.native.shell.p ψ
    ∀ (part : HmsosSampledShellWindingPart) (r m : ℕ) (e : Fin (m + 1) → E)
        (f : SourceRGVacuumColorDatum (r + 1)),
      ‖hmsosSampledShell_seedWindingTaylorColour Γ T.native T.shells T.prescription
          T.compensated T.seed τ j ρ cg part (Subtype.val ∘ e) f‖ ≤
        ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
          sourceRGFixedMarkAllocationRow θ u (fun k => BW / RW ^ k) (r + 1) (m + 1)) := by
  obtain ⟨cMin, hcMinEq, hcΓMin, hAll⟩ :=
    nativeWindingHistoryMass_le (F := F) hHs hK hc₁ hcΓ hκW hρW hI hlo
  refine ⟨cMin, hcMinEq, hcΓMin, fun cg hcg ht' => ?_⟩
  intro Λ
  obtain ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, hHistAll⟩ := hAll cg hcg
  refine ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, ?_⟩
  intro β x y hb hx w d T S hS hInv ψ hψ j Cp ρ hCp hρ hStop hShell hPoint hU hA hWordB
    s N u θ ε E hN Γ τ part r m e fixed
  have hHist := hHistAll T S hS hInv ψ hψ j hCp hρ hStop hShell hPoint hU hA
    (fun mask e hf hm => T.runningSourceFixedRow_summable_of_wordBudget j hρW hRW hU hWordB
      mask e hf hm)
  have hClose := sourcePositions_close_of_nativeWindingThreshold hHs E (N := N)
    (by dsimp only [N]; exact_mod_cast hN)
  have hPhys := @hHist E hClose r m
  let Fd := SourceRGVacuumColorDatum (r + 1)
  let Hist (f : Fd) := JetKernelOneStepWickHistories f.family.blackVertex f.family.whiteVertex
  let Alloc := Fin (m + 1) → Fin (r + 1)
  let pins (o : Alloc) := Finset.univ.image o
  let count (o : Alloc) (i : Fin (r + 1)) := Fintype.card {k : Fin (m + 1) // o k = i}
  let mult (o : Alloc) := (∏ i, ((count o i).factorial : ℝ)) / ((m + 1).factorial : ℝ)
  let tuple (o : Alloc) (i : Fin (r + 1)) (k : Fin (count o i)) :=
    (e ((Fintype.equivFin {k : Fin (m + 1) // o k = i}).symm k).val).val
  let cell (o : Alloc) (f : Fd) (h : Hist f) :=
    let role := jetKernelOneStepInputRole f.selection
      (fun i k => jetKernelOneStepColorRepresentative (f.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let Image := {δ : Fin (r + 1) → Γ // δ (o 0) = 0 ∧ ∀ i ∉ pins o, δ i = 0}
    let atom := hmsosSampledShell_seedWindingTaylorHistory Γ T.native T.shells T.prescription
      T.compensated T.seed τ j ρ cg f h (Subtype.val ∘ e) o
    match part with
    | .principal => ∑' z : X, atom .principal z ⟨0, rfl, fun _ _ => rfl⟩
    | .long => ∑' z : X × Image, atom .long z.1 z.2
  have hs : 0 < s := div_pos T.native.shell.dStar.property (pow_pos zero_lt_two j)
  have hGram : 0 < cg := hcΓ.trans_le (hcΓMin.trans hcg)
  have hΛ : 0 < Λ := div_pos hc₁ hGram
  have hθ : 0 < θ := div_pos (mul_pos hs (mul_pos (div_pos hCp hGram) hFactor)) hΛ
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg hL₀.le (Real.exp_nonneg _)) hs.le
  let t := (5 / 4 : ℝ) * (Real.sqrt cg / ρW)
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) hρW.le)
  let inc (o : Alloc) (i : Fin (r + 1)) (n : ℕ) (color : Fin (n + 2) → Bool) :=
    let mask := jetKernelOneStepWordColorMask color
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let cap := if count o i = 0 then (U.maskedDegreeNorm κW s n mask).toReal
      else (∑' z, T.runningSourceFixedRow j κW mask (tuple o i) z) /
        ((n + 2).factorial : ℝ)
    (if count o i = 0 then (s ^ 2)⁻¹ else s⁻¹) * ρW ^ (n + 2) *
      (Real.sqrt s) ^ (n + 2) * cap
  have hIn (o : Alloc) (i : Fin (r + 1)) :=
    (T.nativeWindingInputProfile_of_wordBudget j hρW hRW hU hWordB (tuple o i)).2
  have hMarked (o : Alloc) (i : Fin (r + 1)) : count o i ≠ 0 ↔ i ∈ pins o := by
    rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
    constructor
    · rintro ⟨⟨k, hk⟩⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    · intro hi
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
      exact ⟨⟨k, hk⟩⟩
  have hCell (f : Fd) (h : Hist f) (o : Alloc) : ‖cell o f h‖ ≤
      (ε * θ ^ ((pins o).card - 1) * (Λ ^ r / ((r + 1).factorial : ℝ)) *
        (∏ i, t ^ (f.degree i + 2))) * ∏ i, inc o i (f.degree i) (f.color i) := by
    let physicalInput (i : Fin (r + 1)) :=
      (if i ∈ pins o then s⁻¹ else (s ^ 2)⁻¹) * ρW ^ (f.degree i + 2) *
            (Real.sqrt s) ^ (f.degree i + 2) *
          (if i ∈ pins o then
            (∑' z, T.runningSourceFixedRow j κW
              (jetKernelOneStepWordColorMask (f.color i)) (tuple o i) z) /
                ((f.degree i + 2).factorial : ℝ)
          else ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
            j).maskedDegreeNorm κW s (f.degree i)
            (jetKernelOneStepWordColorMask (f.color i))).toReal)
    have hInEq (i : Fin (r + 1)) : physicalInput i = inc o i (f.degree i) (f.color i) := by
      by_cases hi : i ∈ pins o
      · simp only [physicalInput, inc, ite_eq_left hi, ite_eq_right ((hMarked o i).2 hi)]
      · simp only [physicalInput, inc, ite_eq_right hi,
          ite_eq_left (not_not.mp (mt (hMarked o i).mp hi))]
    refine (hPhys f h e o part).trans_eq ?_
    change ε * (Λ ^ r / ((r + 1).factorial : ℝ)) * (∏ i, t ^ (f.degree i + 2)) *
        θ ^ ((pins o).card - 1) * (∏ i, physicalInput i) = _
    rw [Finset.prod_congr rfl (fun i _ => hInEq i)]
    ac_rfl
  let major (o : Alloc) (f : Fd) := ∑ h, ‖cell o f h‖
  have hMajor (o : Alloc) :
      Summable (major o) ∧
      (∑' f, major o f) ≤
        (ε * θ ^ ((pins o).card - 1)) * sampledOmitted_countedArityFactor (r + 1) Λ *
          ∏ i, if i ∈ pins o then BW / RW ^ (count o i) else u := by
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
        · simpa only [inc, ite_eq_right hi, ite_eq_left ((not_not.mp (mt (hMarked o i).mp hi)))]
            using (hIn o i).2.2
    · unfold sampledOmitted_countedArityFactor
      split_ifs <;> positivity
  have hmult (o : Alloc) : 0 ≤ mult o := by dsimp only [mult]; positivity
  let mass (f : Fd) := ∑ o, mult o * major o f
  have hMass : Summable mass := summable_sum fun o _ => (hMajor o).1.mul_left (mult o)
  have hRow : ‖hmsosSampledShell_seedWindingTaylorColour Γ T.native T.shells T.prescription
      T.compensated T.seed τ j ρ cg part (Subtype.val ∘ e) fixed‖ ≤ mass fixed := by
    unfold hmsosSampledShell_seedWindingTaylorColour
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
  simp only [mass, Summable.tsum_finsetSum (fun o _ => (hMajor o).1.mul_left (mult o)),
    tsum_mul_left]
  simp only [sourceRGFixedMarkAllocationRow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  exact (mul_le_mul_of_nonneg_left (hMajor o).2 (hmult o)).trans_eq (by
    change _ = ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
      (mult o * θ ^ ((pins o).card - 1) *
        ∏ i, if i ∈ pins o then BW / RW ^ (count o i) else u))
    ac_rfl)

/-- **hWind on the native seed** (port of `vacuumWindingColourTaylorSummabilityAt`): at fixed
arity `r + 1`, the signed winding colour readouts are absolutely summable in the source order
on `card E · ‖X‖ < RW`, above the torus threshold `nativeWindingThreshold Hs E`. -/
theorem nativeWindingColour_summable (T : Packet8NativeTrajectoryAt hb hx w d)
    (S : RGTorusShape) {Hs : ℝ} (hHs : 1 ≤ Hs) (hS : rgTorusShapeNorm S ≤ Hs)
    (ψ : AddChar (ℤ × ℤ) ℂ) (hψ : ∀ z, ‖ψ z‖ = 1) (j : ℕ)
    {K c₁ cΓ Cp κW ρW ρ RW BW : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hCp : 0 < Cp)
    (hκW : 0 < κW) (hρW : 0 < ρW) (hρ : 0 < ρ) (hRW : 0 < RW)
    {I lo : ℝ} (hI : 1 ≤ I) (hInv : ‖jetAdaptedMomentumInverse T.native‖ ≤ I) (hlo : 0 < lo)
    (hStop : lo ≤ (S.scale : ℝ) * infraredScale T.native.shell j)
    (hShell : SourceRGShellBounds T.native j K c₁ cΓ (T.shells j))
    (hPoint : ∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
          Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κW ρW (infraredScale T.native.shell j))
    (hA : ∀ (f : ℕ) (E : Finset CoefficientRgEdge) (α : Fin f → JetLeg) (z : Fin f → ℤ × ℤ),
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A f α z) 0)
    (hWordB : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κW ρW e) ∧
      (∑' z, T.runningSourceWordRow j κW ρW e z) * RW ^ m ≤ BW) :
    ∃ cMin : ℝ, cMin = lastMode_physicalShellGramCost Hs I lo c₁ cΓ ∧ cΓ ≤ cMin ∧
    ∀ cg : ℝ, cMin ≤ cg →
    4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρW)) ≤ 1 / 4 →
    ∀ (E : Finset CoefficientRgEdge), nativeWindingThreshold Hs E ≤ S.scale →
    ∀ (X : CoefficientRgFiniteSource E), (E.card : ℝ) * ‖X‖ < RW →
    let Γ := torusFirstStepModePeriodLattice S
    let τ := finiteVolumeBBFFlavorTwist T.native.shell.p ψ
    ∀ (part : HmsosSampledShellWindingPart) (r : ℕ) (t : SourceRGVacuumColorDatum (r + 1)),
      Summable (fun m : ℕ => ‖∑ e : Fin (m + 1) → E, (∏ i, X (e i)) *
        hmsosSampledShell_seedWindingTaylorColour Γ T.native T.shells T.prescription
          T.compensated T.seed τ j ρ cg part (Subtype.val ∘ e) t‖) := by
  obtain ⟨cMin, hcMinEq, hcΓMin, hAll⟩ :=
    nativeWindingColour_le (F := F) (BW := BW) hHs hK hc₁ hcΓ hκW hρW hRW hI hlo
  refine ⟨cMin, hcMinEq, hcΓMin, fun cg hcg ht' E hN X hX => ?_⟩
  intro Γ τ part r t
  obtain ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, hBoundAll⟩ := hAll cg hcg ht'
  have hBound := hBoundAll T S hS hInv ψ hψ j hCp hρ hStop hShell hPoint hU hA hWordB
  have hB := hBound E hN part r
  let s := infraredScale T.native.shell j
  let N : ℝ := S.scale
  let u := ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
    κW ρW s).toReal
  let Λ := c₁ / cg
  let θ := s * ((Cp / cg) * factor) / Λ
  let ε := L₀ * Real.exp (-c₀ * Real.sqrt (N * s)) * s
  let Fac := sampledOmitted_countedArityFactor (r + 1) Λ
  let a : ℝ := (E.card : ℝ) * ‖X‖
  have hs : 0 < s := div_pos T.native.shell.dStar.property (pow_pos zero_lt_two j)
  have hGram : 0 < cg := hcΓ.trans_le (hcΓMin.trans hcg)
  have hΛ : 0 < Λ := div_pos hc₁ hGram
  have hθ : 0 < θ := div_pos (mul_pos hs (mul_pos (div_pos hCp hGram) hFactor)) hΛ
  have hε : 0 ≤ ε := mul_nonneg (mul_nonneg hL₀.le (Real.exp_nonneg _)) hs.le
  have hFac : 0 ≤ Fac := by
    dsimp only [Fac]
    unfold sampledOmitted_countedArityFactor
    split_ifs <;> positivity
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := by positivity
  rcases (Finset.eq_empty_or_nonempty E) with hE | ⟨e₀, he₀⟩
  · subst hE
    have : ∀ m : ℕ, IsEmpty (Fin (m + 1) → (∅ : Finset CoefficientRgEdge)) := fun m =>
      ⟨fun e => Finset.notMem_empty _ (e 0).property⟩
    refine summable_zero.congr fun m => ?_
    have := this m
    simp
  have hBW : 0 ≤ BW := by
    obtain ⟨_, hle⟩ := hWordB one_ne_zero (fun _ : Fin 1 => e₀)
    refine le_trans (mul_nonneg (tsum_nonneg fun z => ?_) (pow_nonneg hRW.le 1)) hle
    dsimp only [runningSourceWordRow, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    positivity
  let B' (k : ℕ) := BW / RW ^ k * a ^ k
  have hB' (k : ℕ) : 0 ≤ B' k := by dsimp only [B']; positivity
  have hq : a / RW < 1 := (div_lt_one hRW).2 hX
  have hSum : Summable (fun m => B' (m + 1)) := by
    have hg := (summable_geometric_of_lt_one (div_nonneg ha hRW.le) hq).mul_left BW
    refine ((summable_nat_add_iff 1).mpr hg).congr fun m => ?_
    dsimp only [B']
    rw [div_pow]
    field_simp
  have hAlloc := (sourceAllocation_fixedMark_tsum_of_summable (k := r + 1) hθ hu B' hB' hSum).1
  refine (hAlloc.mul_left (ε * Fac)).of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
  have hRad := sourceRGFixedMarkAllocationRow_mul_radius θ u a (fun k => BW / RW ^ k) (r + 1)
    (m + 1)
  change _ ≤ ε * Fac * sourceRGFixedMarkAllocationRow θ u B' (r + 1) (m + 1)
  rw [show sourceRGFixedMarkAllocationRow θ u B' (r + 1) (m + 1) =
      sourceRGFixedMarkAllocationRow θ u (fun k => BW / RW ^ k) (r + 1) (m + 1) * a ^ (m + 1)
      from hRad]
  refine (norm_sum_le _ _).trans ?_
  have hTerm (e : Fin (m + 1) → E) : ‖(∏ i, X (e i)) *
      hmsosSampledShell_seedWindingTaylorColour Γ T.native T.shells T.prescription
        T.compensated T.seed τ j ρ cg part (Subtype.val ∘ e) t‖ ≤
      ‖X‖ ^ (m + 1) * (ε * (Fac * sourceRGFixedMarkAllocationRow θ u (fun k => BW / RW ^ k)
        (r + 1) (m + 1))) := by
    rw [norm_mul]
    refine mul_le_mul ?_ (hB m e t) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    rw [norm_prod]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (X (e i)))
        (fun i _ => norm_le_pi_norm X (e i))
  refine (Finset.sum_le_sum fun e _ => hTerm e).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul]
  dsimp only [a]
  push_cast
  ring
end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

