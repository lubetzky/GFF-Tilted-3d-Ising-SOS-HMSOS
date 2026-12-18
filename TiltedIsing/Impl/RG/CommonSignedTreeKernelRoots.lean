-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelHistory
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import Mathlib.Tactic

/-! # Signed root addresses and the all-scale mass target

The spatial recursion uses full kernels.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology
open scoped BigOperators ENNReal

noncomputable section

variable (D : KernelChart)

structure KernelRoots (p : Fin 2 → ℝ × ℝ) where
  Ix : Type
  term : Ix → JetKernel p
  initialR : Ix → Bool
def KernelRoots.map {p} (f : JetKernel p → JetKernel p) (r : KernelRoots p) : KernelRoots p :=
  ⟨r.Ix, f ∘ r.term,r.initialR⟩
def KernelRoots.insert {p} (B : JetKernel p) (r : KernelRoots p) : KernelRoots p :=
  ⟨Unit ⊕ r.Ix, Sum.elim (fun _ => B) r.term, Sum.elim (fun _ => false) r.initialR⟩
def KernelChart.initialRoots (V : JetKernel D.p) : KernelRoots D.p :=
  let L := D.embed 0 (V.localReadout (infraredScale D.shell 0))
  ⟨Bool, fun b => if b then V.add (L.smul (-1)) else L, id⟩
def KernelChart.rootInput {j : ℕ} (h : Hist j) (r : KernelRoots D.p) :=
  let t := (r.insert ((D.kin j (KernelChart.z h)).smul (-1))).map (JetKernel.normalize (1+KernelChart.z h))
  if j = 0 then t else t.insert (jetLocalQuartic D.p (h (Fin.last j)).1.2.2)
def KernelRoots.contract {p} (g : JetKernelOneStepPairingData p) (r : KernelRoots p) : KernelRoots p :=
  let I := r.Ix
  let A := JetKernelOneStepCanonicalSelfIndex × I
  let B := (k : ℕ) × JetKernelOneStepColorDatum (k+2) × (Fin (k+2) → I)
  ⟨I ⊕ A ⊕ B, Sum.elim r.term (Sum.elim
    (fun a => JetKernel.oneStepColorContraction g 1 a.1.datum (fun _ => r.term a.2))
    (fun b => (JetKernel.oneStepColorContraction g (b.1+2) b.2.1
      (fun i => r.term (b.2.2 i))).smul ((b.1+2).factorial : ℂ)⁻¹)),
   Sum.elim r.initialR (Sum.elim (fun a => r.initialR a.2)
     (fun b => decide (∃ i, r.initialR (b.2.2 i) = true)))⟩
def KernelChart.rootFull (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) : ℕ → KernelRoots D.p
  | 0 => D.initialRoots V
  | j+1 =>
    let pre := D.rootInput (j:=j) (fun i => h i.val) (rootFull V h j)
    let out := pre.contract (D.pair (j:=j) (fun i => h i.val))
    (out.map (D.rem (j+1))).insert (D.oldLocal (j:=j+1) (fun i => h i.val))
def KernelChart.rootOut (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ) :=
  let pre := D.rootInput (j:=j) (fun i => h i.val) (D.rootFull V h j)
  pre.contract (D.pair (j:=j) (fun i => h i.val))
abbrev ContractIx (I : Type) :=
  I ⊕ JetKernelOneStepCanonicalSelfIndex × I ⊕
    ((k : ℕ) × JetKernelOneStepColorDatum (k+2) × (Fin (k+2) → I))
def ReadyIx (j : ℕ) (I : Type) := if j = 0 then Unit ⊕ I else Unit ⊕ Unit ⊕ I
def FullIx : ℕ → Type
  | 0 => Bool
  | j+1 => Unit ⊕ ContractIx (ReadyIx j (FullIx j))
theorem KernelChart.ready_ix {j : ℕ} (h : Hist j) (r : KernelRoots D.p) :
    (D.rootInput h r).Ix = ReadyIx j r.Ix := by
  by_cases hj : j = 0 <;> simp [KernelChart.rootInput,ReadyIx,hj,KernelRoots.map,KernelRoots.insert]
theorem KernelChart.full_ix (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ) :
    (D.rootFull V h j).Ix = FullIx j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (Unit ⊕ ContractIx ((D.rootInput (j:=j) (fun i => h i.val) (D.rootFull V h j)).Ix)) =
      (Unit ⊕ ContractIx (ReadyIx j (FullIx j)))
    rw [D.ready_ix,ih]
theorem KernelChart.out_ix (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ) :
    (D.rootOut V h j).Ix = ContractIx (ReadyIx j (FullIx j)) := by
  change ContractIx ((D.rootInput (j:=j) (fun i => h i.val) (D.rootFull V h j)).Ix) = _
  rw [D.ready_ix,D.full_ix]
def RootBound {p} (r : KernelRoots p) (K : JetKernel p) (κ b s x m : ℝ) : Prop :=
  JetKernel.tsum r.term = K ∧
  (∑' i, (r.term i).normAt κ b s) ≤ ENNReal.ofReal x ∧
  (∑' i : {v // r.initialR v = true}, (r.term i.val).normAt κ b s) ≤ ENNReal.ofReal m

def memory (θ : ℝ) (j k : ℕ) : ℝ := (2:ℝ)^(-θ*((j-k:ℕ):ℝ))
/-- Signed shell reconstruction and separate absolute bounds on the dimensionless
local readouts and the fixed spatial remainder. The endpoint is the actual
interaction, whose full jet representative is fixed by `toJetKernel`. -/
def KernelChart.item3At (W : RenormalizedQuasiparticleInteraction)
    (hp : W.fermiPoint = D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (κ b ε δ C : ℝ) (j : ℕ) : Prop :=
  let V : JetKernel D.p := hp ▸ W.toJetKernel
  let out := D.rootOut V h j
  let B := D.step (j:=j) (fun i => h i.val) (D.prescribed V h j)
  let s := infraredScale D.shell (j+1)
  let readout i := jetFlowLocalEncode ((out.term i).localReadout s)
  let rem i := D.rem (j + 1) (out.term i)
  let r₀ := {i : out.Ix // out.initialR i = true}
  let gain := C * δ * memory (3 / 4) (j + 1) 0
  (∀ n a x, HasSum (fun i => (out.term i).value n a x) (B.value n a x)) ∧
  (∀ n a x, HasSum (fun i => (rem i).value n a x) ((D.rem (j + 1) B).value n a x)) ∧
  HasSum readout (jetFlowLocalEncode (B.localReadout s)) ∧
  (∑' i, ENNReal.ofReal ‖readout i‖) ≤ ENNReal.ofReal (C * ε) ∧
  (∑' i : r₀, ENNReal.ofReal ‖readout i.val‖) ≤ ENNReal.ofReal gain ∧
  (∑' i, (rem i).normAt κ b s) ≤ ENNReal.ofReal (C * ε) ∧
  (∑' i : r₀, (rem i.val).normAt κ b s) ≤ ENNReal.ofReal gain

end
end TiltedIsing.Impl.RG.Packet3
