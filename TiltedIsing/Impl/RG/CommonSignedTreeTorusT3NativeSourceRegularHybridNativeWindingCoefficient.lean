-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeWindingColour
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingPrefix
import Mathlib.Tactic

/-! # Native winding coefficients and their summed prefixes

Port of `HmsosFiniteSourceCertificate.vacuumWindingAbsoluteTaylorAt` and of the summation in
`HmsosFiniteSourceCertificate.vacuumWindingPrefixesAt_of_commonLift` to the native seed `T.seed`, with the
uniform constants of `nativeWindingColour_le`.

* `nativeWindingCoefficient_le`: the retained coefficient (all colours with complete degrees
  at most `2 d`) has the counted allocation majorant; same proof as `nativeWindingColour_le`,
  with the colour sum taken inside (canonical ending).
* `nativeWindingRead_prefix_le`: every finite prefix over the connected order `r` of the
  winding readout is at most `ε · (6 BW)`, `ε = L₀ e^{-c₀ √(N s_j)} s_j`, under the arity
  smallness `Λ (u + θ BW) ≤ 1/2` and the packing `card E · radius ≤ RW / 2`
  (`hmsosSampledShell_windingPrefix_le_of_commonLift_and_countedTaylor`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Transfer Dimers Lozenge
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Native winding coefficient bound, uniform constants** (port of
`vacuumWindingAbsoluteTaylorAt`). Same constants as `nativeWindingColour_le`; the
bound is for the retained coefficient at any degree cutoff `dd`. The word-budget radius `RW` and
bound `BW` are quantified after `L₀, c₀, factor` (they do not enter them), so `BW` may depend on
the shell `j`. -/
theorem nativeWindingCoefficient_le {Hs : ℝ} (hHs : 1 ≤ Hs)
    {K c₁ cΓ κW ρW I lo : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hκW : 0 < κW) (hρW : 0 < ρW) (hI : 1 ≤ I) (hlo : 0 < lo) :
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
    ∀ (j : ℕ) {Cp ρ RW BW : ℝ}, 0 < Cp → 0 < ρ → 0 < RW →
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
    ∀ (part : HmsosSampledShellWindingPart) (dd r m : ℕ) (e : Fin (m + 1) → E),
      ‖hmsosSampledShell_seedWindingTaylorCoefficient Γ T.native T.shells T.prescription
          T.compensated T.seed τ j ρ cg part dd (Subtype.val ∘ e) r‖ ≤
        ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
          sourceRGFixedMarkAllocationRow θ u (fun k => BW / RW ^ k) (r + 1) (m + 1)) := by
  obtain ⟨cMin, hcMinEq, hcΓMin, hAll⟩ :=
    nativeWindingHistoryMass_le (F := F) hHs hK hc₁ hcΓ hκW hρW hI hlo
  refine ⟨cMin, hcMinEq, hcΓMin, fun cg hcg ht' => ?_⟩
  intro Λ
  obtain ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, hHistAll⟩ := hAll cg hcg
  refine ⟨L₀, c₀, factor, hL₀, hc₀, hFactor, ?_⟩
  intro β x y hb hx w d T S hS hInv ψ hψ j Cp ρ RW BW hCp hρ hRW hStop hShell hPoint hU hA hWordB
    s N u θ ε E hN Γ τ part dd r m e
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
  let keep (f : Fd) := ∀ i, f.degree i + 2 ≤ 2 * dd
  let row (f : Fd) := if keep f then ∑ h : Hist f, ∑ o : Alloc, (mult o : ℂ) * cell o f h else 0
  have hDom (f : Fd) : ‖row f‖ ≤ mass f := by
    by_cases hf : keep f
    · rw [show row f = _ from ite_eq_left hf]
      unfold mass major
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
      rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hmult o)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hmult o)
    · rw [show row f = 0 from ite_eq_right hf, norm_zero]
      exact Finset.sum_nonneg (fun o _ => mul_nonneg (hmult o)
        (Finset.sum_nonneg fun h _ => norm_nonneg (cell o f h)))
  have hRow : Summable (fun f => ‖row f‖) :=
    hMass.of_nonneg_of_le (fun f => norm_nonneg (row f)) hDom
  have hEq : hmsosSampledShell_seedWindingTaylorCoefficient Γ T.native T.shells T.prescription
      T.compensated T.seed τ j ρ cg part dd (Subtype.val ∘ e) r = ∑' f, row f := by
    unfold hmsosSampledShell_seedWindingTaylorCoefficient
    apply tsum_congr
    intro f
    by_cases hf : keep f
    · simp only [row, keep, ite_eq_left hf]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro o _
      push_cast [mult]
      cases part <;> rfl
    · simp only [row, keep, ite_eq_right hf]
  rw [hEq]
  refine (norm_tsum_le_tsum_norm hRow).trans ((hRow.tsum_le_tsum hDom hMass).trans ?_)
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

/-- **Summed winding prefix.** A coefficient family with the counted allocation majorant has,
under the arity smallness `Λ (u + θ BW) ≤ 1/2` and the packing `card E · radius ≤ RW / 2`, every
finite prefix of its readout at `X` (with `‖X‖ ≤ radius`) bounded by `ε · (6 BW)`. Specialization
of `hmsosSampledShell_windingPrefix_le_of_commonLift_and_countedTaylor` to one outgoing word. -/
theorem nativeWindingRead_prefix_le {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E)
    (coef : (m : ℕ) → (Fin (m + 1) → CoefficientRgEdge) → ℕ → ℂ)
    {u θ Λ BW RW radius ε : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hBW : 0 ≤ BW)
    (hRW : 0 < RW) (hr : 0 ≤ radius) (hPack : (E.card : ℝ) * radius ≤ RW / 2)
    (hε : 0 ≤ ε) (hSmall : Λ * (u + θ * BW) ≤ 1 / 2) (hX : ‖X‖ ≤ radius)
    (hCoef : ∀ r m (e : Fin (m + 1) → E), ‖coef m (Subtype.val ∘ e) r‖ ≤
      ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
        sourceRGFixedMarkAllocationRow θ u (fun k => BW / RW ^ k) (r + 1) (m + 1))) :
    ∀ R : ℕ, (∑ r ∈ Finset.range R,
      ‖∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef m (Subtype.val ∘ e) r‖) ≤
        ε * (6 * BW) := by
  have hPack' : (Fintype.card E : ℝ) * radius ≤ RW / 2 := by
    simpa only [Fintype.card_coe] using hPack
  have hEntry (e : E) : ‖X e‖ ≤ radius := (norm_le_pi_norm X e).trans hX
  have h := hmsosSampledShell_windingPrefix_le_of_commonLift_and_countedTaylor
    (Q := Unit) (fun _ => 1) (fun _ => one_pos) X
    hu hθ hΛ hBW hRW hr hPack' hε hSmall hEntry
    (fun r _ => ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef m (Subtype.val ∘ e) r)
    (fun m e r _ => match m with
      | 0 => 0
      | k + 1 => coef k (Subtype.val ∘ e) r)
    (fun r _ => rfl)
    (fun r m e => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, one_mul]
      exact hCoef r m e)
  intro R
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, one_mul] using h R

/-- **Abstract assembly of the diagonal defect.** If the diagonal value is the series of
`retained + principal + long`, the bulk value is the series of `full`, and the finite prefixes of
`‖full − retained‖`, `‖principal‖` and `‖long‖` are bounded by `A`, `B₁`, `B₂`, then the
diagonal value differs from the bulk value by at most `A + B₁ + B₂`. -/
theorem diagonal_sub_bulk_le_of_prefixes (retained principal long full : ℕ → ℂ)
    (hFull : Summable full) {A B₁ B₂ : ℝ}
    (hA : ∀ R : ℕ, (∑ r ∈ Finset.range R, ‖full r - retained r‖) ≤ A)
    (hB₁ : ∀ R : ℕ, (∑ r ∈ Finset.range R, ‖principal r‖) ≤ B₁)
    (hB₂ : ∀ R : ℕ, (∑ r ∈ Finset.range R, ‖long r‖) ≤ B₂) :
    ‖(∑' r, (retained r + principal r + long r)) - ∑' r, full r‖ ≤ A + B₁ + B₂ := by
  have sA : Summable fun r => ‖full r - retained r‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hA
  have s₁ : Summable fun r => ‖principal r‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hB₁
  have s₂ : Summable fun r => ‖long r‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hB₂
  have hRet : Summable retained := by
    refine (hFull.sub sA.of_norm).congr fun r => ?_
    ring
  have hEq : (∑' r, (retained r + principal r + long r)) - ∑' r, full r =
      (∑' r, principal r) + (∑' r, long r) - ∑' r, (full r - retained r) := by
    have hR : ∑' r, retained r = (∑' r, full r) - ∑' r, (full r - retained r) := by
      rw [← hFull.tsum_sub sA.of_norm]
      congr 1
      funext r
      ring
    rw [(hRet.add s₁.of_norm).tsum_add s₂.of_norm, hRet.tsum_add s₁.of_norm, hR]
    ring
  rw [hEq]
  have tA := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hA
  have t₁ := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hB₁
  have t₂ := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hB₂
  calc
    _ ≤ ‖(∑' r, principal r) + ∑' r, long r‖ + ‖∑' r, (full r - retained r)‖ := norm_sub_le _ _
    _ ≤ (‖∑' r, principal r‖ + ‖∑' r, long r‖) + ‖∑' r, (full r - retained r)‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ (B₁ + B₂) + A := by
      gcongr
      · exact (norm_tsum_le_tsum_norm s₁).trans t₁
      · exact (norm_tsum_le_tsum_norm s₂).trans t₂
      · exact (norm_tsum_le_tsum_norm sA).trans tA
    _ = A + B₁ + B₂ := by ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

