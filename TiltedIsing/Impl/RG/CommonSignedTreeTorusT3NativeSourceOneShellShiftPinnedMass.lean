-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftQuotientSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedSpatial

/-! # Pinned spatial mass for shifted child profiles -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem root_mul_prod_mul {V : Type*} [Fintype V]
    (root : V) (f : V → ℝ) (w : ℝ) :
    f root * ((∏ i : {i : V // i ≠ root}, f i.val) * w) = (∏ i, f i) * w := by
  have h : (∏ i ∈ Finset.univ.erase root, f i) = ∏ i : {i : V // i ≠ root}, f i.val :=
    Finset.prod_subtype _ (fun i => by simp) f
  rw [← h, ← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ root)]
  ring

/-- Sum lifted lines against periodic nonroot profiles and a planar root.
The point costs apply to the sums of lines over a displacement fibre,
while the integrated costs apply to the complete line rows. -/
theorem sourcedGraphSpatialTsum_le_of_pinnedQuotientProfiles
    {X Q V : Type*} [AddCommGroup X] [AddCommGroup Q] [Fintype Q] [Fintype V]
    {Y : V → Type*} (π : X →+ Q) (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (pins : Finset {i : V // i ≠ root})
    (A : (i : V) → Y i → Q → ℝ) (hA : ∀ i y q, 0 ≤ A i y q)
    (Aroot : Y root → X → ℝ) (hAroot : ∀ y t, 0 ≤ Aroot y t)
    (hRootFiber : ∀ y q, (∑' t : {t : X // π t = q}, Aroot y t.val) = A root y q)
    (hRootRows : ∀ y, Summable (Aroot y))
    (bulk : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hdom : ∀ i : {i : V // i ≠ root}, i ∉ pins → ∀ y q, A i.val y q ≤ bulk i.val y)
    (hBulkSum : ∀ i : {i : V // i ≠ root}, i ∉ pins → Summable (bulk i.val))
    (hPinnedSum : ∀ i : pins, Summable (fun v : Y i.val.val × Q => A i.val.val v.1 v.2))
    (hRootSum : Summable (fun v : Y root × Q => A root v.1 v.2))
    (hBulk : ∀ i : {i : V // i ≠ root}, i ∉ pins → (∑' y, bulk i.val y) ≤ N i.val)
    (hPinned : ∀ i : pins, (∑' v : Y i.val.val × Q, A i.val.val v.1 v.2) ≤ N i.val.val)
    (hRoot : (∑' v : Y root × Q, A root v.1 v.2) ≤ N root)
    (row : ((i : V) → Y i) → {i : V // i ≠ root} → X → ℝ)
    (P B : {i : V // i ≠ root} → ℝ)
    (hP₀ : ∀ i, 0 ≤ P i) (hB₀ : ∀ i, 0 ≤ B i)
    (hrow : ∀ y i x, 0 ≤ row y i x) (hRowSum : ∀ y i, Summable (row y i)) :
    let line (y : (i : V) → Y i) (i : {i : V // i ≠ root}) (q : Q) :=
      ∑' z : {z : X // π z = q}, row y i z.val
    (∀ y i, i ∈ pins → ∀ q, line y i q ≤ P i) →
    (∀ y i, i ∉ pins → (∑' q, line y i q) ≤ B i) →
    let ZX := {x : V → X // x root = 0}
    let mass (v : (((i : V) → Y i) × X) × ZX) := Aroot (v.1.1 root) v.1.2 *
      ((∏ i : {i : V // i ≠ root}, A i.val (v.1.1 i.val) (π (v.2.val i.val) + π v.1.2)) *
        ∏ i, row v.1.1 i (v.2.val i.val - v.2.val (renormalizedAnchorParent G hc root i)))
    Summable mass ∧ (∑' v, mass v) ≤ (∏ i, N i) * ((∏ i ∈ pins, P i) *
      ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val) := by
  intro line hPoint hLine ZX mass
  let ZQ := {x : V → Q // x root = 0}
  let U := (i : V) → Y i
  let cap := (∏ i, N i) * ((∏ i ∈ pins, P i) *
    ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val)
  have hQ := sourcedGraphSpatialTsum_of_mixedProfiles (X := Q) (Y := Y) G hc root pins A hA bulk N
    hdom hBulkSum hPinnedSum hRootSum hBulk hPinned hRoot line P B hP₀ hB₀
    (fun y i q => tsum_nonneg fun z => hrow y i z.val) hPoint
    (fun _ _ _ => Summable.of_finite) hLine
  let F (v : (U × Q) × ZQ) := (∏ i, A i (v.1.1 i) (v.2.val i + v.1.2)) *
    ∏ i, line v.1.1 i (v.2.val i.val - v.2.val (renormalizedAnchorParent G hc root i))
  change Summable F ∧ (∑' v, F v) ≤ cap at hQ
  let rhs (v : U × Q) := (∑' t : {t : X // π t = v.2}, Aroot (v.1 root) t.val) *
    ∑ x : ZQ, (∏ i : {i : V // i ≠ root}, A i.val (v.1 i.val) (x.val i.val + v.2)) *
      ∏ i, line v.1 i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  have hRhs (v : U × Q) : rhs v = ∑' x : ZQ, F (v, x) := by
    rw [tsum_fintype]
    simp only [rhs, hRootFiber, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    let a (i : V) := A i (v.1 i) (x.val i + v.2)
    have hr : a root = A root (v.1 root) v.2 := by simp only [a, x.property, zero_add]
    change A root (v.1 root) v.2 * ((∏ i : {i : V // i ≠ root}, a i.val) * _) =
      (∏ i, a i) * _
    rw [← hr]
    exact root_mul_prod_mul root a _
  have hR : Summable rhs := hQ.1.prod.congr (fun v => (hRhs v).symm)
  have hRB : (∑' v, rhs v) ≤ cap := calc
    _ = ∑' v : U × Q, ∑' x : ZQ, F (v, x) := tsum_congr hRhs
    _ = ∑' v, F v := hQ.1.tsum_prod.symm
    _ ≤ _ := hQ.2
  have h := sourcedGraphSpatialTsum_le_of_quotientProfiles (Y := U) π G hc root
    (fun y => Aroot (y root)) (fun y => hAroot (y root)) (fun y => hRootRows (y root))
    (fun y i => A i.val (y i.val)) (fun y i => hA i.val (y i.val)) row hrow hRowSum cap
  exact h hR hRB

end TiltedIsing.Impl.RG
