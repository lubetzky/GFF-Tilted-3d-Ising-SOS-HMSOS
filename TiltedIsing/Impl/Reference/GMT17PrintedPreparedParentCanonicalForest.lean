-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import Mathlib.Tactic

/-! # Signed canonical forest rows tested by the common packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The canonical row at its retained degree, with the original input
mask and the signed connected forest kept at each joint placement. -/
@[expose] noncomputable def preparedParentCanonicalForestRow
    {p : Fin 2 → Momentum} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (g : JetKernelOneStepPairingData p) (K : Fin r → JetKernel p)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Position) : ℂ :=
  jetKernelOneStepAlternating (fun b y =>
    jetKernelOneStepDatumNormalization d.family *
      ∑' z : Fin (d.pairs + d.pairs) → JetLeg × Position,
        jetKernelOneStepInputProduct d.family (jetKernelOneStepMaskedInput d.family d.mask K)
          (jetKernelOneStepOccurrences z b y) *
        gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors d.external)
          (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial d.external)) a x

/-- Convert the actual canonical coefficient to the signed forest
at the selected color datum. No absolute pairing expansion is used. -/
theorem preparedParentCanonicalForestRow_eq_value
    {p : Fin 2 → Momentum} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (g : JetKernelOneStepPairingData p) (K : Fin r → JetKernel p)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Position) :
    preparedParentCanonicalForestRow d g K a x =
      (JetKernel.oneStepColorContraction g r d K).value d.external a x := by
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  rw [JetKernel.oneStepColorContraction_value, jetKernelOneStepAlternatingContraction]
  unfold preparedParentCanonicalForestRow
  congr 1
  funext b y
  symm
  exact jetKernelOneStepNormalizedContraction_eq_forest d.family
    (fun i => (d.length i).symm ▸ d.even i) g.value
    (jetKernelOneStepMaskedInput d.family d.mask K) b y

private theorem canonicalForest_value_cast {p : Fin 2 → Momentum} (K : JetKernel p)
    {m n : ℕ} (h : m = n) (a : Fin n → JetLeg) (x : Fin n → Position) :
    K.value n a x = K.value m (a ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst n
  rfl

/-- The canonical datum tested by the same charge packets as the printed
endpoint. The retained test still has the low-form factorial and the
outer child insertion factor can be applied to this equality. -/
theorem preparedParentCanonicalColor_lowForm_eq_signedForest
    {p : Fin 2 → Momentum} {r n j : ℕ} (D : InfraredShellData)
    (d : JetKernelOneStepColorDatum r) (hd : d.external = n + 2)
    (g : JetKernelOneStepPairingData p) (K : Fin r → JetKernel p) (q : Probe j (n + 2)) :
    let φ := preparedParentCellProbe D q
    (JetKernel.oneStepColorContraction g r d K).lowForm n φ =
      (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ a : Fin (n + 2) → JetLeg,
        ∑' x : Fin (n + 2) → Position,
          preparedParentCanonicalForestRow d g K (a ∘ Fin.cast hd) (x ∘ Fin.cast hd) *
            ∏ i, φ.jetValue i (a i) (x i) := by
  intro φ
  unfold JetKernel.lowForm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply tsum_congr
  intro x
  rw [preparedParentCanonicalForestRow_eq_value, canonicalForest_value_cast _ hd a x]

/-- Absolute summability of the canonical endpoint on the transported
printed packets follows from its raw root mass on the same prefix. -/
theorem preparedParentCanonicalCommonTest_hasSum_of_rootMass
    (D : KernelChart) (W : RenormalizedQuasiparticleInteraction)
    (hp : W.fermiPoint = D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j n : ℕ) {κ b ε δ C : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < infraredScale D.shell (j + 1))
    (item3 : D.item3At W hp h κ b ε δ C j) (q : Probe (j + 1) (n + 2)) :
    let V : JetKernel D.p := hp ▸ W.toJetKernel
    let H : Hist j := fun i => h i.val
    let out := D.rootOut V h j
    let B := D.step H (D.prescribed V h j)
    let φ := preparedParentCellProbe D.shell q
    (∑' i, (out.term i).normAt κ b (infraredScale D.shell (j + 1))) < ⊤ →
      Summable (fun i => ‖(out.term i).lowForm n φ‖) ∧
        HasSum (fun i => (out.term i).lowForm n φ) (B.lowForm n φ) := by
  intro V H out B φ hm
  exact GMT17NativeShell.preparedParentCanonicalTest_hasSum_of_rootMass
    D W hp h j n hκ hb hs item3 φ
    (preparedParentCellProbe_summableFirst D.shell (Nat.succ_pos j) q) hm

end TiltedIsing.Impl.Reference.GMT17Printed
