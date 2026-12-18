-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Addresses

/-! # Item 4 on the prescribed-history production chart -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal BigOperators

/-- Independent directions through the observation shell. The prescribed centre
comes from the chart. The moving covariance uses one relative amplitude per
shell, with its field units transformed by the moving incoming ratio.
The outgoing scalar is an independent supplied coordinate. -/
structure Item4Pencil (D : KernelChart) where
  V : JetKernel D.p
  history : ℕ → JetFlowLocalVector × ℂ
  covarianceDirection : ℕ → JetKernelOneStepPairingData D.p
  relativeActivity : ℕ → ℝ
  activity : ℝ
  ratio : ℂ

variable {D : KernelChart} {J : ℕ} {Qin Qout : JetKernelTreeNormParameters}

local notation "E" => Item4EndpointCoordinates D.p Qin J
local notation "X" => JetKernelTreeFullSpace D.p Qout

/-- All births up to the observation, with their ordered suffix addresses. -/
def Item4MarkedIx (D : KernelChart) (J : ℕ) : Type :=
  (k : Fin (J + 1)) × (c : Item4BirthChannel) ×
    Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val)

/-- The production action, at the endpoint and scalar parameters of the pencil. -/
noncomputable def Item4Pencil.action (P : Item4Pencil D) (x : E) : JetKernel D.p :=
  D.item4Action P.V (x.endpoint.smul (P.activity : ℂ)) P.history P.covarianceDirection J
    (x.pencil P.activity P.relativeActivity P.ratio)

/-- The canonical ordinary root family of the same action. -/
noncomputable def Item4Pencil.roots (P : Item4Pencil D) (x : E) : KernelRoots D.p :=
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + a.history
  let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
  D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g J

/-- Evaluate a seed at the moving ordinary history and covariance.
Only the independent primitive directions enter the differentiated slots. -/
noncomputable def Item4Pencil.seed (P : Item4Pencil D) (x v : E) (k : ℕ)
    (c : Item4BirthChannel) : Item4Seed D.p (Item4SeedIx D.loc k c) :=
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + a.history
  let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
  D.item4Seed (P.V.add (x.endpoint.smul (P.activity : ℂ))) (v.endpoint.smul (P.activity : ℂ))
    u d.history g (fun i => rescalePairing (P.covarianceDirection i) (d.1.covariance i)) k c

/-- Evaluate one actual distinguished occurrence on the same ordinary family
as the value series. The birth shell is included when the suffix is empty. -/
noncomputable def Item4Pencil.mark (P : Item4Pencil D) (x v : E)
    (a : Item4MarkedIx D J) : JetKernel D.p :=
  let t := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + t.history
  let g := D.item4Pair P.history u P.covarianceDirection t.1.covariance
  D.item4Propagate (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g a.1.val
    (P.seed x v a.1.val a.2.1).term (J - a.1.val) a.2.2

/-- The supplied outgoing ratio varies on a disc relative to its nonzero divisor. -/
noncomputable def Item4Pencil.zRef (P : Item4Pencil D) (x : E) : ℂ :=
  P.ratio + (1 + P.ratio) * x.2.2.2

/-- The quartic read from the untrimmed action at the observation shell. -/
noncomputable def Item4Pencil.quartic (P : Item4Pencil D) (x : E) : ℂ :=
  ((P.action x).localReadout (infraredScale D.shell (J + 1))).quartic

/-- The incoming quartic at the observation shell, including shell zero's
independent coordinate used for the beta subtraction. -/
noncomputable def Item4Pencil.lambda (P : Item4Pencil D) (x : E) : ℂ :=
  ((P.history + (x.pencil P.activity P.relativeActivity P.ratio).history) J).1.2.2

/-- The prescribed-history beta with the reference divisor
(§5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]). -/
noncomputable def Item4Pencil.beta (P : Item4Pencil D) (x : E) : ℂ :=
  P.quartic x / (1 + P.zRef x) ^ 2 - P.lambda x

/-- Ordinary terms and their fixed trims lift to the outgoing Banach space.
The marked lifts use bounded operators on the full endpoint/history domain. -/
structure Item4Lift (D : KernelChart) (Qin Qout : JetKernelTreeNormParameters) (J : ℕ) where
  value : Item4RootIx J → Item4EndpointCoordinates D.p Qin J → JetKernelTreeFullSpace D.p Qout
  trim : Item4RootIx J → Item4EndpointCoordinates D.p Qin J → JetKernelTreeFullSpace D.p Qout
  marked : Item4MarkedIx D J →
    Item4EndpointCoordinates D.p Qin J →
      Item4EndpointCoordinates D.p Qin J →L[ℂ] JetKernelTreeFullSpace D.p Qout
  trimMarked : Item4MarkedIx D J →
    Item4EndpointCoordinates D.p Qin J →
      Item4EndpointCoordinates D.p Qin J →L[ℂ] JetKernelTreeFullSpace D.p Qout

/-- The action represented by the ordinary signed Banach-space sum. -/
noncomputable def Item4Lift.action (L : Item4Lift D Qin Qout J) (x : E) : X :=
  ∑' i, L.value i x

/-- The remainder represented by the termwise fixed trim. -/
noncomputable def Item4Lift.remainder (L : Item4Lift D Qin Qout J) (x : E) : X :=
  ∑' i, L.trim i x

/-- The canonical addressed lift and one normal envelope for ordinary
values, their Fréchet derivatives, and the distinguished operators,
on the inner activity-scaled ball. -/
def Item4Pencil.NormalReserve (P : Item4Pencil D) (L : Item4Lift D Qin Qout J)
    (rWide r : ℝ) : Prop :=
  (∀ i, DifferentiableOn ℂ (L.value i) (ball 0 rWide) ∧
    DifferentiableOn ℂ (L.trim i) (ball 0 rWide)) ∧
  (∀ x ∈ ball (0 : E) rWide, ∀ i,
    (L.value i x).val = (P.roots x).term i ∧
    (L.trim i x).val = D.rem (J + 1) ((P.roots x).term i)) ∧
  ∃ e : Item4RootIx J ⊕ Item4MarkedIx D J → ℝ, Summable e ∧
    ∀ x ∈ ball (0 : E) r,
      (L.action x).val = P.action x ∧
      (L.remainder x).val = D.rem (J + 1) (P.action x) ∧
      (∀ i, ‖L.value i x‖ + ‖L.trim i x‖ +
          ‖fderiv ℂ (L.value i) x‖ + ‖fderiv ℂ (L.trim i) x‖ ≤ e (.inl i)) ∧
      ∀ a,
        (∀ v, (L.marked a x v).val = P.mark x v a ∧
          (L.trimMarked a x v).val = D.rem (J + 1) (P.mark x v a)) ∧
        ‖L.marked a x‖ + ‖L.trimMarked a x‖ ≤ e (.inr a)

/-- Restricted absolute masses, on the fixed remainder plus dimensionless
local readout. The first-shell ordinary budget at the base point pays
for the moved endpoint, and specializes to the prescribed delta at zero.
The tagged birth restriction retains the ordinary initial-remainder
activity when a covariance child carries that tag. -/
def Item4Pencil.RestrictedMass (P : Item4Pencil D) (x v : E)
    (δ κ b C : ℝ) (k : Fin (J + 1)) : Prop :=
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let δx := δ + P.activity * x.endpointNorm
  let εx := (1 + ‖x‖) * P.activity
  let ordinary := if k.val = 0 then δx else εx
  let initial := δx * memory (3 / 4) k.val 0
  let μ := P.activity * v.endpointNorm
  let a := ‖d.1.covariance k.val‖ * P.relativeActivity k.val
  let rate := C * memory (3 / 4) J k.val
  let endpointActivity := if k.val = 0 then μ else
    ‖(d.history k.val).1‖ + εx * ‖(d.history k.val).2‖
  let I (c : Item4BirthChannel) := Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val)
  let mass (c : Item4BirthChannel) (i : I c) := D.item4OutputActivity J κ b (P.mark x v ⟨k, c, i⟩)
  let tag (c : Item4BirthChannel) (i : I c) :=
    (P.seed x v k.val c).initialR (item4BirthOccurrence (J - k.val) i)
  let line (c : Item4BirthChannel) (i : I c) :=
    (P.seed x v k.val c).treeLine (item4BirthOccurrence (J - k.val) i)
  (∑' i, mass .endpoint i) ≤ ENNReal.ofReal (rate * endpointActivity) ∧
  (∑' i : {i : I .endpoint // tag .endpoint i = true}, mass .endpoint i.val) ≤
    ENNReal.ofReal (rate * (if k.val = 0 then μ else initial * ‖(d.history k.val).2‖)) ∧
  (∑' i, mass .unary i) ≤ ENNReal.ofReal (rate * a * ordinary) ∧
  (∑' i, mass .branch i) ≤ ENNReal.ofReal (rate * a * ordinary ^ 2) ∧
  (∀ tree : Bool,
    (∑' i : {i : I .unary // line .unary i = tree}, mass .unary i.val) ≤
      ENNReal.ofReal (rate * a * ordinary) ∧
    (∑' i : {i : I .branch // line .branch i = tree}, mass .branch i.val) ≤
      ENNReal.ofReal (rate * a * ordinary ^ 2) ∧
    (∑' i : {i : I .unary // line .unary i = tree ∧ tag .unary i = true}, mass .unary i.val) ≤
      ENNReal.ofReal (rate * a * initial) ∧
    (∑' i : {i : I .branch // line .branch i = tree ∧ tag .branch i = true}, mass .branch i.val) ≤
      ENNReal.ofReal (rate * a * ordinary * initial))

/-- The birth induction must identify the sums at every base point.
The seed and propagation maps are the canonical ones above. -/
def Item4Pencil.BirthDifferential (P : Item4Pencil D) (L : Item4Lift D Qin Qout J)
    (r δ κ b C : ℝ) : Prop :=
  ∀ x ∈ ball (0 : E) r, ∀ v : E,
    HasSum (fun a => L.marked a x v) (fderiv ℂ L.action x v) ∧
    HasSum (fun a => L.trimMarked a x v) (fderiv ℂ L.remainder x v) ∧
    ∀ k : Fin (J + 1), P.RestrictedMass x v δ κ b C k

/-- The endpoint-space action, fixed remainder and normalized beta
are Fréchet differentiable at every point of the smaller polydisc. -/
def Item4Pencil.HasDifferential (P : Item4Pencil D) (L : Item4Lift D Qin Qout J)
    (r : ℝ) : Prop :=
  ∀ x ∈ ball (0 : E) r,
    HasFDerivAt L.action (fderiv ℂ L.action x) x ∧
    HasFDerivAt L.remainder (fderiv ℂ L.remainder x) x ∧
    HasFDerivAt P.quartic (fderiv ℂ P.quartic x) x ∧
    HasFDerivAt P.beta (fderiv ℂ P.beta x) x ∧
    ∀ v : E,
      HasSum (fun a => ((L.marked a x v).val.localReadout Qout.s).quartic)
        (fderiv ℂ P.quartic x v) ∧
      fderiv ℂ P.beta x v =
        ((1 + P.zRef x) ^ 2)⁻¹ * fderiv ℂ P.quartic x v -
        (2 * P.quartic x / (1 + P.zRef x) ^ 3) * fderiv ℂ P.zRef x v -
        fderiv ℂ P.lambda x v

/-- Item 4 for the two prescribed-history charts. Choose the input and
output reserves and both relative radii before the depth and activities.
The input endpoint coordinate is a full finite-norm anchored kernel.
The centre has the endpoint budget. The history in the domain
has two masses, four slopes, the normalized quartic and incoming ratio at
each positive shell. At zero only the quartic subtraction varies
independently of the endpoint. The separately supplied ratio supplies
only the outgoing divisor. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
def KernelChart.Item4 (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (c₁ cΓ M κ₀ ℓ : ℝ) : Prop :=
  D.sampler = jetF54SamplingKernel A → D.shell = A.shell →
  0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  ∃ (κ κWide b bWide ε₀ C rWide r : ℝ) (hκ : 0 < κ) (hκWide : κ < κWide)
    (hb : 1 ≤ b) (hbWide : 2 * b ≤ bWide),
    κWide ≤ κ₀ ∧
    0 < ε₀ ∧ ε₀ ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    0 < C ∧ 0 < r ∧ r < rWide ∧ rWide < 1 ∧
    (1 + rWide) * ε₀ ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    let θ : {x : ℝ // 0 < x} :=
      ⟨Real.sqrt 2 * κWide, mul_pos (Real.sqrt_pos.2 (by norm_num)) (hκ.trans hκWide)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p)
      (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 →
      1 + zRef ≠ 0 →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      (∀ k ≤ J, 0 < η k) →
      Nonempty (JetKernelTreeShellControl (D.pair (j := 0) (fun i => h i.val))
        θ.val (infraredScale D.shell 0) c₁ cΓ) →
      Nonempty (JetKernelTreeShellControl (dg 0)
        θ.val (infraredScale D.shell 0) (η 0 * c₁) (η 0 * cΓ)) →
      (∀ k < J,
        let H : Hist (k + 1) := fun i => h i.val
        let s := infraredScale D.shell (k + 1)
        ‖(h (k + 1)).1‖ ≤ ε.val ∧ ‖(h (k + 1)).2‖ ≤ ε.val ∧
        match D.loc with
        | .taylor =>
          Nonempty (JetKernelTreeShellControl (D.oldUnitPair H) θ.val s c₁ cΓ) ∧
          Nonempty (JetKernelTreeShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ))
        | .sine =>
          Nonempty (SineBranchShellControl (D.oldUnitPair H) θ.val s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ) M)) →
      let V : JetKernel D.p := hp ▸ W.toJetKernel
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) ((mul_pos (by norm_num) (zero_lt_one.trans_le hb)).trans_le hbWide),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨V, h, dg, η, ε.val, zRef⟩
      ∃ L : Item4Lift D Qin Qout J,
        P.NormalReserve L rWide r ∧ P.BirthDifferential L r δ κ b C ∧ P.HasDifferential L r

end TiltedIsing.Impl.RG.Packet3
