-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexTerminalFromMergers
public import TiltedIsing.Impl.RG.WardMergerFiniteCutoffLimits

/-! # Complex Ward merger reads at finite cutoff and in the cutoff limit -/

public section

open Filter Metric
open scoped Topology
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

noncomputable section

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)

/-- Linear response of the retained read to an already joined insertion. -/
@[expose] def complexWardStemLinear (n j : ℕ) : Field D L →ₗ[ℂ] ℂ where
  toFun := complexWardStem D g L true n j
  map_add' := by
    intro x y
    rw [complexWardStem_eq_evolution, complexWardStem_eq_evolution, complexWardStem_eq_evolution, map_add]
    simp [complexWardRead, packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, mul_add]
  map_smul' := by
    intro a x
    rw [complexWardStem_eq_evolution, complexWardStem_eq_evolution, map_smul]
    simp [complexWardRead, packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, map_smul, mul_smul]

/-- The linear response evaluates to the signed propagated stem. -/
theorem complexWardStemLinear_apply (n j : ℕ) (x : Field D L) :
    complexWardStemLinear D g L n j x = complexWardStem D g L true n j x := rfl

private def complexWardFresh (b : Bool) (j : ℕ) : Field D L →ₗ[ℂ] Field D L →ₗ[ℂ] Field D L :=
  if b then freshCore (packet7C3RetainedCovariance D L j)
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j L)
  else
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
    let z := P.scalarRatio (limitLocalValues c V)
    let R := rescaleEven (m := irDim c L) (1+z)⁻¹
    (freshCore (P.shellCovariance c L j z) (gmt20NativeShellInput P c L z (V L))).compl₁₂ R R

private theorem complexWardFresh_apply (b : Bool) (j : ℕ) (x y : Field D L) :
    complexWardFresh D g L b j x y = complexWardRead D g L b j x y 0 := by
  cases b <;> simp only [complexWardFresh, complexWardRead, Bool.false_eq_true, ite_false, ite_true,
    LinearMap.compl₁₂_apply, freshCore_apply, packet7C3WardAbsorbedWeight, map_zero]

/-- The immediate and delayed complex mergers act on the two initial singleton marks. -/
def complexWardMerger (j : ℕ) (n : Option ℕ) : Field D L →ₗ[ℂ] Field D L →ₗ[ℂ] ℂ :=
  let U := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
  let P := (LinearMap.id : Field D L →ₗ[ℂ] Field D L) -
    (Algebra.linearMap ℂ (Field D L)).comp scalarPart
  match n with
  | none => ((complexWardFresh D g L true j).compl₁₂ U U).compr₂ scalarPart
  | some k => ((complexWardFresh D g L false j).compl₁₂ U U).compr₂
      ((complexWardStemLinear D g L k (j+1)).comp P)

/-- Bilinear merger evaluation on the UV limit gives the actual absorbed history reads. -/
theorem complexWardMerger_eq (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (j n : ℕ) :
    let A := packet7C3WardAbsorbedMarks D g L ω₁ ω₂ a₁ a₂
    complexWardMerger D g L j none (A 0).1 (A 0).2.1 =
      scalarPart (complexWardRead D g L true j (A j).1 (A j).2.1 0) ∧
    complexWardMerger D g L j (some n) (A 0).1 (A 0).2.1 =
      complexWardStem D g L true n (j+1) (complexWardAdvance D g L j (A j).1 (A j).2.1 0) := by
  intro A
  let R := nativeReceivingTransfer D g L
  have evolve (x : ℕ → Field D L) (h : ∀ t, x (t+1) = R t (x t)) :
      sourceRemainderEvolution R 0 j (x 0) = x j := by
    induction j with
    | zero => simp only [sourceRemainderEvolution, LinearMap.id_apply]
    | succ i ih =>
      rw [sourceRemainderEvolution, ite_eq_left (Nat.zero_le i), LinearMap.comp_apply, ih]
      exact (h i).symm
  have hx : sourceRemainderEvolution R 0 j (A 0).1 = (A j).1 := by
    apply evolve (fun t => (A t).1)
    intro t
    simp only [A, packet7C3WardAbsorbedMarks, R, packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks,
      Packet7C3MarkedWeight.normalizedMarks, nativeReceivingTransfer, nativeSourceTransfer,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]
  have hy : sourceRemainderEvolution R 0 j (A 0).2.1 = (A j).2.1 := by
    apply evolve (fun t => (A t).2.1)
    intro t
    simp only [A, packet7C3WardAbsorbedMarks, R, packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks,
      Packet7C3MarkedWeight.normalizedMarks, nativeReceivingTransfer, nativeSourceTransfer,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]
  change sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A 0).1 = (A j).1 at hx
  change sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j (A 0).2.1 = (A j).2.1 at hy
  constructor <;> simp only [complexWardMerger, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hx, hy,
    complexWardFresh_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Algebra.linearMap_apply, complexWardStemLinear, LinearMap.coe_mk, AddHom.coe_mk, complexWardAdvance]

private theorem complexWardMark_scalar_tendsto {m : ℕ} (E : Alg m →ₗ[ℂ] ℂ) (X : ℤ → Alg m)
    (hX : ∀ u, ∃ v, Tendsto (fun N => (basis m).coord u (X N)) atTop (𝓝 v)) :
    Tendsto (fun N => E (X N)) atTop (𝓝 (E (packet7C3UVMarkLimit X))) := by
  have hCoord u : Tendsto (fun N => (basis m).coord u (X N)) atTop
      (𝓝 (limUnder atTop (fun N => (basis m).coord u (X N)))) := by
    obtain ⟨v, hv⟩ := hX u
    rw [hv.limUnder_eq]
    exact hv
  have hExpand (Y : Alg m) : E Y = ∑ u, (basis _).coord u Y * E (basis _ u) := by
    conv_lhs => rw [← (basis _).sum_repr Y]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hLimit : E (packet7C3UVMarkLimit X) =
      ∑ u, (limUnder atTop (fun N => (basis m).coord u (X N))) * E (basis m u) := by
    simp only [packet7C3UVMarkLimit, map_sum, map_smul, smul_eq_mul]
  rw [hLimit]
  refine (tendsto_finsetSum Finset.univ (fun u _ => (hCoord u).mul_const (E (basis _ u)))).congr' ?_
  exact Eventually.of_forall fun N => (hExpand (X N)).symm

/-- At a fixed period the complex UV, delayed and immediate merger prices
pass from the cutoff reads to the exact absorbed marks. -/
theorem complexWardMergers_le_of_cutoffBounds
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) (B : ℝ) (H : ℕ) :
    let W N := (packet7C3WardUVWeight D g L N ω₁ ω₂ a₁ a₂).normalizedMarks
    let A := packet7C3WardAbsorbedMarks D g L ω₁ ω₂ a₁ a₂
    (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (W N).2.2) atTop (𝓝 v)) →
    (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (W N).1) atTop (𝓝 v)) →
    (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (W N).2.1) atTop (𝓝 v)) →
    (∀ᶠ N in atTop, ‖complexWardStem D g L true H 0 (W N).2.2‖ ≤ B * q ^ H) →
    (∀ j n, j + 1 + n = H → ∀ᶠ N in atTop,
      ‖complexWardMerger D g L j (some n) (W N).1 (W N).2.1‖ ≤ B * q ^ (2*j) * q ^ n) →
    (∀ᶠ N in atTop,
      ‖complexWardMerger D g L H none (W N).1 (W N).2.1‖ ≤ B * q ^ (2*H)) →
    ‖complexWardStem D g L true H 0 (A 0).2.2‖ ≤ B * q ^ H ∧
    (∀ j n, j + 1 + n = H →
      ‖complexWardStem D g L true n (j+1) (complexWardAdvance D g L j (A j).1 (A j).2.1 0)‖ ≤
        B * q ^ (2*j) * q ^ n) ∧
    ‖scalarPart (complexWardRead D g L true H (A H).1 (A H).2.1 0)‖ ≤ B * q ^ (2*H) := by
  intro W A hMixed hFirst hSecond hUV hJoin hNow
  refine ⟨?_, ?_, ?_⟩
  · let E := complexWardStemLinear D g L H 0
    let X (N : ℤ) := (W N).2.2
    have hUV' : ∀ᶠ N in atTop, ‖E (X N)‖ ≤ B * q ^ H := hUV
    change ‖E (packet7C3UVMarkLimit X)‖ ≤ B * q ^ H
    exact le_of_tendsto (complexWardMark_scalar_tendsto E X hMixed).norm hUV'
  · intro j n hStop
    have hEq := (complexWardMerger_eq D g L ω₁ ω₂ a₁ a₂ j n).2
    rw [← hEq]
    simpa only [packet7C3WardAbsorbedMarks, W] using
      (packet8Ward_pairMerger_norm_le_of_cutoff_bound (complexWardMerger D g L j (some n))
        (fun N => (W N).1) (fun N => (W N).2.1) (B * q ^ (2*j) * q ^ n)
        hFirst hSecond (hJoin j n hStop))
  · have hEq := (complexWardMerger_eq D g L ω₁ ω₂ a₁ a₂ H 0).1
    rw [← hEq]
    simpa only [packet7C3WardAbsorbedMarks, W] using
      (packet8Ward_pairMerger_norm_le_of_cutoff_bound (complexWardMerger D g L H none)
        (fun N => (W N).1) (fun N => (W N).2.1) (B * q ^ (2*H))
        hFirst hSecond hNow)

/-- The uniform cutoff prices on the complex disc give the same
half-rate terminal majorant on the volume filter. -/
theorem testedWardComplexTerminal_halfRate_of_cutoffMergers
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : ℝ → (ℤ × ℤ) → ℂ)
    (r B : ℝ) (hB : 0 ≤ B) :
    let W (L : ℝ) (g : ℂ) (N : ℤ) :=
      (packet7C3WardUVWeight D g L N ω₁ ω₂ (a₁ L) (a₂ L)).normalizedMarks
    (∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (W L g N).2.2) atTop (𝓝 v)) ∧
      (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (W L g N).1) atTop (𝓝 v)) ∧
      (∀ u, ∃ v, Tendsto (fun N => (basis _).coord u (W L g N).2.1) atTop (𝓝 v)) ∧
      (∀ᶠ N in atTop, ‖complexWardStem D g L true H 0 (W L g N).2.2‖ ≤ B * q ^ H) ∧
      (∀ j n, j + 1 + n = H → ∀ᶠ N in atTop,
        ‖complexWardMerger D g L j (some n) (W L g N).1 (W L g N).2.1‖ ≤ B * q ^ (2*j) * q ^ n) ∧
      (∀ᶠ N in atTop,
        ‖complexWardMerger D g L H none (W L g N).1 (W L g N).2.1‖ ≤ B * q ^ (2*H))) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ‖packet7C3WardTestedTerminalScalar D g L ω₁ ω₂ (a₁ L) (a₂ L) H‖ ≤ C * q ^ H := by
  intro W h
  apply testedWardComplexTerminal_halfRate_of_fixedMergers D ω₁ ω₂ a₁ a₂ r B hB
  intro H
  filter_upwards [h H] with L hL
  intro g hg
  obtain ⟨hMixed, hFirst, hSecond, hUV, hJoin, hNow⟩ := hL g hg
  exact complexWardMergers_le_of_cutoffBounds D g L ω₁ ω₂ (a₁ L) (a₂ L) B H
    hMixed hFirst hSecond hUV hJoin hNow

end
end TiltedIsing.Impl.RG.Weak51.WardMerger
