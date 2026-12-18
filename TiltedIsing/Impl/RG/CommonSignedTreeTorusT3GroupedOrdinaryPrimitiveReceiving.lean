-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitiveFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSamplerAtoms
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSampler
import Mathlib.Tactic

/-! # Site receiving tests of an ordinary quadratic primitive -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

private theorem symbolPhase_translate_root (α : Fin 2 → Fin 4)
    (q : Fin 2 → ℝ × ℝ) (x : Fin 2 → Pt) (root : Pt) :
    jetSymbolPhase α q (fun i => x i + root) =
      jetSymbolPhase α q (fun _ => root) * jetSymbolPhase α q x := by
  rw [jetSymbolPhase_translate]
  have hzero : jetSymbolPhase α q (fun _ => 0) = 1 := by
    simp [jetSymbolPhase, rgIntegerDisplacement, momentumPairing]
  have h := jetSymbolPhase_translate α q (fun _ => 0) root
  simp only [zero_add, hzero, one_mul] at h
  rw [h, mul_comm]

private theorem ordinaryPrimitiveTest_eq_slots
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (X : Fin 2 → Pt) (y : Fin 2 → Q[T]) :
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    (∑ χ : Fin 2 → AddChar Q[T] ℂ,
      let q := singletonGridMomentum G A α χ
      singletonReceivingMultiplier G A k ζ α χ y *
        (jetSymbolPhase α q X * jetWordMultiplier α b q)) =
      (∏ i, absoluteSitePhase τ (α i) (X i)) *
        ∏ i, physicalT3PreparedSiteSlot G A k ζ
          ((α i, b i), QuotientAddGroup.mk (X i)) (y i) := by
  intro D τ
  have hτ (f : Fin 2) (x : Pt) : ‖τ f x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p (physicalTorusBoundary G)
      (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) f x
  simp only [physicalT3PreparedSiteSlot, Finset.mul_sum, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro χ _
  let q := singletonGridMomentum G A α χ
  have hphase : jetSymbolPhase α q X =
      ∏ i, finiteVolumeJetChargeCharacter (α i) (q i) (X i) := by
    simp only [jetSymbolPhase, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Complex.ofReal_mul]
    rfl
  change singletonReceivingMultiplier G A k ζ α χ y * (jetSymbolPhase α q X *
    jetWordMultiplier α b q) = _
  simp only [singletonReceivingMultiplier, hphase, jetWordMultiplier, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hc : finiteVolumeJetChargeCharacter (α i) (q i) (X i) =
      absoluteSitePhase τ (α i) (X i) *
        finiteVolumeBBFCharge (α i) (χ i) (QuotientAddGroup.mk (X i)) :=
    chargedAbsoluteSite_eq_quotient τ hτ (α i) (χ i) (X i)
  rw [hc, sub_eq_add_neg, AddChar.map_add_eq_mul]
  dsimp only [q, singletonGridMomentum, D, τ]
  ring

/-- The ordered site test of an ordinary quadratic word, including
the charge phase of its lifted positions in both slots. -/
@[expose] noncomputable def physicalT3OrdinaryQuadraticProbe
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (root : Pt) (y : Fin 2 → Q[T]) (a : Fin 2 → JetMultiIndex) (v : Pt) : ℂ :=
  let τ := G.flavorTwist (physicalNativeShellChart A)
  let X (i : Fin 2) := (![0, v] : Fin 2 → Pt) i + root
  (∏ i, absoluteSitePhase τ (α i) (X i)) *
    ∏ i, physicalT3PreparedSiteSlot G A k ζ ((α i, a i), QuotientAddGroup.mk (X i)) (y i)

/-- Test the local polynomial of a retained ordinary quadratic input
in the same physical units as its sample. -/
@[expose] noncomputable def physicalT3OrdinaryQuadraticLocalTest
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (root z : Pt) (y : Fin 2 → Q[T]) : ℂ :=
  ∑ χ : Fin 2 → AddChar Q[T] ℂ,
    let q := singletonGridMomentum G A α χ
    singletonReceivingMultiplier G A k ζ α χ y *
      (jetSymbolPhase α q (fun _ => root) *
        (jetWordMultiplier α b q * (1 + if (∑ i, (b i).order) = 0 then
          jetDirectionalMultiplier (α 1) ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ ⟨(q 1).1, (q 1).2⟩ else 0)))

/-- One sampled remainder emission at its ordered derivative
word. The input displacement is still a parameter of both factors. -/
@[expose] noncomputable def physicalT3OrdinaryQuadraticReceivingSample
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (root z : Pt) (y : Fin 2 → Q[T]) (m : JetMultiIndex) (v : Pt) : ℂ :=
  let D := physicalNativeShellChart A
  letI : JetSamplingKernel := jetF54SamplingKernel D
  if hm : m.order = 2 - ∑ i, (b i).order then
    jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * jetTaylorSampling D.shell k m.order z v *
      physicalT3OrdinaryQuadraticProbe G A k ζ α root y
        (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) v
  else 0

/-- The physical receiving factor at a retained ordinary quadratic
input decomposes into the local Fourier test and the actual output
words, including the complement of an independent sample window. The
charged phase restores every emitted lift in the native quotient units.
The equality holds at each receiving pair before any upper BBF sum. -/
theorem physicalT3_ordinaryQuadraticPrimitive_receiving_eq_local_add_sample
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (root z : Pt) (y : Fin 2 → Q[T]) (W : Finset Pt) :
    let probe := physicalT3OrdinaryQuadraticProbe G A k ζ α root y
    let localValue := physicalT3OrdinaryQuadraticLocalTest G A k ζ α b root z y
    let row := physicalT3OrdinaryQuadraticReceivingSample G A k ζ α b hb root z y
    probe b z = localValue + (∑ m : JetMultiIndex, ∑ v ∈ W, row m v) +
      ∑ m : JetMultiIndex, ∑' v : {v : Pt // v ∉ W}, row m v.val := by
  intro probe localValue row
  let D := physicalNativeShellChart A
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let r := 2 - ∑ i, (b i).order
  let C := Fin 2 → AddChar Q[T] ℂ
  let q (χ : C) := singletonGridMomentum G A α χ
  let F (χ : C) := singletonReceivingMultiplier G A k ζ α χ y
  let f (χ : C) := F χ * jetSymbolPhase α (q χ) (fun _ => root)
  let B (a : Fin 2 → JetMultiIndex) (v : Pt) (χ : C) :=
    jetSymbolPhase α (q χ) ![0, v] * jetWordMultiplier α a (q χ)
  let Loc (χ : C) := jetWordMultiplier α b (q χ) * (1 + if (∑ i, (b i).order) = 0 then
    jetDirectionalMultiplier (α 1) ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ ⟨(q χ 1).1, (q χ 1).2⟩ else 0)
  let t (χ : C) (m : JetMultiIndex) (v : Pt) :=
    if hm : m.order = r then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * jetTaylorSampling D.shell k m.order z v *
        B (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) v χ
    else 0
  have hprobe (a : Fin 2 → JetMultiIndex) (v : Pt) :
      probe a v = ∑ χ : C, f χ * B a v χ := by
    dsimp only [probe, physicalT3OrdinaryQuadraticProbe]
    rw [← ordinaryPrimitiveTest_eq_slots G A k ζ α a (fun i => (![0, v] : Fin 2 → Pt) i + root) y]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [f, F, B, q]
    rw [symbolPhase_translate_root]
    ring
  have hrow (m : JetMultiIndex) (v : Pt) : row m v = ∑ χ : C, f χ * t χ m v := by
    dsimp only [row, physicalT3OrdinaryQuadraticReceivingSample, t]
    split_ifs
    · change _ * probe _ v = _
      rw [hprobe, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    · simp
  have hloc : localValue = ∑ χ : C, f χ * Loc χ := by
    unfold localValue physicalT3OrdinaryQuadraticLocalTest
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [f, F, Loc, q]
    exact (mul_assoc _ _ _).symm
  have hπ : jetEnlargedSamplingRadius D k ≤ Real.pi := by
    have h := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k
    linarith [h.1, h.2]
  have hχ (χ : C) : f χ * B b z χ = f χ * Loc χ +
      (∑ m : JetMultiIndex, ∑ v ∈ W, f χ * t χ m v) +
      ∑ m : JetMultiIndex, ∑' v : {v : Pt // v ∉ W}, f χ * t χ m v.val := by
    by_cases h : F χ = 0
    · have hf : f χ = 0 := by simp [f, h]
      simp [hf]
    · have hq := singletonReceivingMomentum_le_samplingRadius G A k ζ α χ y h
      have he := (physicalT3_ordinaryQuadraticPrimitive_fourier_eq_local_add_sample
        D.shell k (jetF54SamplingKernel_valid D k) (R := jetEnlargedSamplingRadius D k)
        le_rfl hπ α (q χ) hq b hb z).2 W
      change B b z χ = Loc χ + (∑ m : JetMultiIndex, ∑ v ∈ W, t χ m v) +
        ∑ m : JetMultiIndex, ∑' v : {v : Pt // v ∉ W}, t χ m v.val at he
      simp only [← Finset.mul_sum, tsum_mul_left, ← mul_add]
      exact congrArg (f χ * ·) he
  have hs (χ : C) (m : JetMultiIndex) :
      Summable (fun v : {v : Pt // v ∉ W} => f χ * t χ m v.val) := by
    by_cases h : F χ = 0
    · have hf : f χ = 0 := by simp [f, h]
      simp [hf]
    · have hq := singletonReceivingMomentum_le_samplingRadius G A k ζ α χ y h
      have he := (physicalT3_ordinaryQuadraticPrimitive_fourier_eq_local_add_sample
        D.shell k (jetF54SamplingKernel_valid D k) (R := jetEnlargedSamplingRadius D k)
        le_rfl hπ α (q χ) hq b hb z).1 m
      exact ((he.of_norm).mul_left (f χ)).subtype {v : Pt | v ∉ W}
  simp_rw [hprobe, hrow, hloc]
  have htail (m : JetMultiIndex) :
      (∑' v : {v : Pt // v ∉ W}, ∑ χ : C, f χ * t χ m v.val) =
        ∑ χ : C, ∑' v : {v : Pt // v ∉ W}, f χ * t χ m v.val :=
    Summable.tsum_finsetSum (fun χ _ => hs χ m)
  simp_rw [htail]
  rw [Finset.sum_comm (s := (Finset.univ : Finset JetMultiIndex)) (t := (Finset.univ : Finset C))]
  have hfinite : (∑ m : JetMultiIndex, ∑ v ∈ W, ∑ χ : C, f χ * t χ m v) =
      ∑ χ : C, ∑ m : JetMultiIndex, ∑ v ∈ W, f χ * t χ m v := by
    calc
      _ = ∑ m : JetMultiIndex, ∑ χ : C, ∑ v ∈ W, f χ * t χ m v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hfinite, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun χ _ => hχ χ

/-- The constant and first-order part of the quadratic input test
uses a single emitted site. This isolates the slope in the same
site units as the kinetic subtraction before absolute values. -/
theorem physicalT3_ordinaryQuadraticLocalTest_eq_onsite
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (root z : Pt) (y : Fin 2 → Q[T]) :
    let probe := physicalT3OrdinaryQuadraticProbe G A k ζ α root y
    physicalT3OrdinaryQuadraticLocalTest G A k ζ α b root z y =
      probe b 0 + if (∑ i, (b i).order) = 0 then ∑ a : Fin 2,
        (jetMomentumCoordinate (rgIntegerDisplacement z) a : ℂ) *
          probe ![JetMultiIndex.zero, JetMultiIndex.unit a] 0 else 0 := by
  intro probe
  let C := Fin 2 → AddChar Q[T] ℂ
  let q (χ : C) := singletonGridMomentum G A α χ
  let F (χ : C) := singletonReceivingMultiplier G A k ζ α χ y *
    jetSymbolPhase α (q χ) (fun _ => root)
  have hprobe (b' : Fin 2 → JetMultiIndex) :
      probe b' 0 = ∑ χ : C, F χ * jetWordMultiplier α b' (q χ) := by
    dsimp only [probe, physicalT3OrdinaryQuadraticProbe]
    have hX (i : Fin 2) : (![0, 0] : Fin 2 → Pt) i + root = root := by
      fin_cases i <;> simp
    simp_rw [hX]
    rw [← ordinaryPrimitiveTest_eq_slots G A k ζ α b' (fun _ => root) y]
    apply Finset.sum_congr rfl
    intro χ _
    exact (mul_assoc _ _ _).symm
  have hdir (p : ℝ × ℝ) :
      jetDirectionalMultiplier (α 1) ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ ⟨p.1, p.2⟩ =
        ∑ a : Fin 2, (jetMomentumCoordinate (rgIntegerDisplacement z) a : ℂ) *
          jetLegMultiplier (α 1) (JetMultiIndex.unit a) p := by
    simp [Fin.sum_univ_two, jetDirectionalMultiplier, Complex.inner,
      jetLegMultiplier, JetMultiIndex.unit, jetMomentumCoordinate, rgIntegerDisplacement]
    ring
  have hloc : physicalT3OrdinaryQuadraticLocalTest G A k ζ α b root z y =
      (∑ χ : C, F χ * (jetWordMultiplier α b (q χ) *
        (1 + if (∑ i, (b i).order) = 0 then
          jetDirectionalMultiplier (α 1) ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ ⟨(q χ 1).1, (q χ 1).2⟩ else 0))) := by
    unfold physicalT3OrdinaryQuadraticLocalTest
    apply Finset.sum_congr rfl
    intro χ _
    exact (mul_assoc _ _ _).symm
  by_cases h : (∑ i, (b i).order) = 0
  · have hb (i : Fin 2) : b i = JetMultiIndex.zero := by
      have ho : (b i).order ≤ 0 := h ▸
        Finset.single_le_sum (fun j _ => Nat.zero_le ((b j).order)) (Finset.mem_univ i)
      apply Subtype.ext
      funext a
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
        (fun j _ => Nat.zero_le ((b i).val j)) (Finset.mem_univ a)).trans ho)
    have hm (χ : C) : jetWordMultiplier α b (q χ) = 1 := by
      simp [jetWordMultiplier, hb]
    have hu (a : Fin 2) (χ : C) :
        jetWordMultiplier α ![JetMultiIndex.zero, JetMultiIndex.unit a] (q χ) =
          jetLegMultiplier (α 1) (JetMultiIndex.unit a) (q χ 1) := by
      simp [jetWordMultiplier, Fin.prod_univ_two]
    rw [hloc]
    simp only [ite_eq_left h, hprobe, hm, hu, mul_one, one_mul, hdir, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro χ _
    ring
  · simp only [hloc, ite_eq_right h, add_zero, mul_one, hprobe]

/-- At the emitted jet word of an admitted Taylor index, the spatial
factor in the quotient receiving test is the actual plane quadratic
sample at the original input occurrence. The charged output test and
the lower input amplitude are kept as separate factors. -/
theorem physicalT3_ordinaryQuadraticReceivingSample_mul_eq_planeSample_of_order
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (K : Raw) (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (root z : Pt) (y : Fin 2 → Q[T]) (m : JetMultiIndex) (v : Pt)
    (hm : m.order = 2 - ∑ i, (b i).order) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let a := jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)
    K 2 (fun i => (α i, b i)) ![0, z] *
      physicalT3OrdinaryQuadraticReceivingSample G A k ζ α b hb root z y m v =
      physicalT3OrdinaryQuadraticSample D.shell k K (fun i => (α i, a i)) b m (z, v) *
        physicalT3OrdinaryQuadraticProbe G A k ζ α root y a v := by
  letI : JetSamplingKernel := jetF54SamplingKernel (physicalNativeShellChart A)
  intro D a
  have h := (jetQuadraticOutputWord_unique b m (jetQuadraticTaylor_add_order_le b m hb hm) a).mpr rfl
  simp only [physicalT3OrdinaryQuadraticReceivingSample, physicalT3OrdinaryQuadraticSample,
    hb, hm, h.1, h.2, D, a, and_self, ite_true, dite_true, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

