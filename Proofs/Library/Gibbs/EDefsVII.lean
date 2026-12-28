import AnnalsGibbs.EReadVII

/-! The local terms of the transfer-matrix derivative on an ordered list
of sites. The last site contributes one boundary field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Matrix Complex Gibbs.Bond Gibbs Product
variable {L : ℕ}

def link (Δ : ℝ) (L i j : ℕ) : Product.Physical L :=
  (Δ:ℂ) • (1 : Product.Physical L) + pair 1 Δ 0 L i j

def fieldZ (g : ℝ) (L i : ℕ) : Product.Physical L :=
  (2*(g:ℂ)) • Sz L i

def inside (Δ g : ℝ) (i : Fin L) (l : List (Fin L)) : Product.Physical L :=
  l.foldr (fun j (r : Fin L → Product.Physical L) a => link Δ L j.val a.val + r j)
    (fun a => -fieldZ g L a.val) i

theorem inside_nil (Δ g : ℝ) (i : Fin L) :
    inside Δ g i [] = -fieldZ g L i.val := rfl

theorem inside_cons (Δ g : ℝ) (i j : Fin L) (l : List (Fin L)) :
    inside Δ g i (j :: l) = link Δ L j.val i.val + inside Δ g j l := rfl

#print axioms inside_nil
#print axioms inside_cons
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
