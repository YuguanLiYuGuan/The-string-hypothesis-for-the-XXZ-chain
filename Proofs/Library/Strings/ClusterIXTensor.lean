import StringsIX.ClusterIXCorrelation

/-! Physical ordering of finite intervals. Packing a matrix with its
length lets associativity be stated as an ordinary equality, including
when a prefix, an interior gap or the suffix is empty. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {r : Bool} {a : ℕ}

abbrev Segment := Σ n : ℕ, Physical n

def pack (X : Physical n) : Segment := ⟨n,X⟩
def empty (n : ℕ) := pack (1:Physical n)
def cat (A B : Segment) := pack (join false A.2 B.2)

def portion (d p : ℕ) (x : ℕ → Bool) : Bits d := fun i => x (p+i.val)

theorem pack_ext {X : Physical n} {Y : Physical m} (h : n=m)
    (he : ∀ x y : ℕ → Bool, X (portion n 0 x) (portion n 0 y) =
      Y (portion m 0 x) (portion m 0 y)) : pack X = pack Y := by
  subst m
  have hh : X = Y := by
    let f (x : Bits n) (i : ℕ) := if hi : i < n then x ⟨i,hi⟩ else false
    have hf (x : Bits n) : portion n 0 (f x) = x := by funext i; simp [portion,f]
    ext x y
    simpa only [hf] using he (f x) (f y)
  rw [hh]

theorem first_part (r : Bool) (d e p : ℕ) (x : ℕ → Bool) :
    first r d e (portion (d+e) p x) = portion d (if r then p+e else p) x := by
  funext i
  cases r
  · rfl
  change x (p+(((i.rev).castAdd e).rev).val) = x (p+e+i.val)
  congr 1
  simp [Fin.rev]
  omega

theorem last_part (r : Bool) (d e p : ℕ) (x : ℕ → Bool) :
    last r d e (portion (d+e) p x) = portion e (if r then p else p+d) x := by
  funext i
  cases r
  · change x (p+(d+i.val)) = x (p+d+i.val)
    rw [add_assoc]
  change x (p+(((i.rev).natAdd d).rev).val) = x (p+i.val)
  congr 1
  simp [Fin.rev]
  omega

theorem cat_assoc (A B C : Segment) :
    cat (cat A B) C = cat A (cat B C) := by
  change pack (join false (join false A.2 B.2) C.2) =
    pack (join false A.2 (join false B.2 C.2))
  refine pack_ext (Nat.add_assoc ..) ?_
  intro x y
  simp only [join,Matrix.of_apply,first_part,last_part,Bool.false_eq_true,ite_false,Nat.add_assoc,mul_assoc]

theorem cat_rev (X : Physical d) (Y : Physical e) :
    pack (join true X Y) = cat (pack Y) (pack X) := by
  change pack (join true X Y) = pack (join false Y X)
  refine pack_ext (Nat.add_comm ..) ?_
  intro x y
  simp only [join,Matrix.of_apply,first_part,last_part,Bool.false_eq_true,ite_false,
    ite_true,mul_comm]

theorem cat_empty (p q : ℕ) : cat (empty p) (empty q) = empty (p+q) :=
  congrArg pack (join_one false p q)

theorem pack_cast (h : d=n) (X : Physical d) :
    pack (h ▸ X : Physical n) = pack X := by subst n; rfl

theorem pack_attach (r : Bool) (i : Fin (n-k)) (X : Physical (k+1)) :
    pack (attach r i X) = cat (cat (empty i.val) (pack X)) (empty (tail i)) := by
  unfold attach insertAt
  rw [pack_cast]
  cases r
  · rfl
  rw [cat_rev,cat_rev,←cat_assoc]
  rfl

theorem pack_product {A B : Physical n} {X Y : Physical d}
    (ha : pack A = pack X) (hb : pack B = pack Y) : pack (A * B) = pack (X * Y) := by
  have h : n=d := congrArg Sigma.fst ha
  subst d
  have hx : A = X := Sigma.mk.inj_iff.mp ha |>.2 |> eq_of_heq
  have hy : B = Y := Sigma.mk.inj_iff.mp hb |>.2 |> eq_of_heq
  rw [hx,hy]

theorem split_product {A B : Physical n} (P S : Segment)
    (ha : pack A = cat P (empty S.1)) (hb : pack B = cat (empty P.1) S) :
    pack (A * B) = cat P S := by
  refine (pack_product ha hb).trans ?_
  change pack (join false P.2 (1:Physical S.1) * join false (1:Physical P.1) S.2) =
    pack (join false P.2 S.2)
  rw [join_mul,mul_one,one_mul]

theorem pack_pair (r : Bool) (i : Fin (n-k)) (j : Fin (n-a)) (hij : i.val+k < j.val)
    (X : Physical (k+1)) (Y : Physical (a+1)) :
    pack (attach r i X * attach r j Y) =
      cat (cat (cat (empty i.val) (pack X)) (empty (gap i j)))
        (cat (pack Y) (empty (tail j))) := by
  obtain ⟨hs,ht,_⟩ := split_lengths i j hij
  apply split_product
  · change pack _ = cat _ (empty (a+1+tail j))
    rw [cat_assoc,cat_empty,pack_attach,←ht,Nat.add_assoc (gap i j)]
  change pack _ = cat (empty (i.val+(k+1)+gap i j)) _
  rw [hs,pack_attach,cat_assoc]

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.pack_ext
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.first_part
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.last_part
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.cat_assoc
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.cat_rev
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.cat_empty
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.pack_cast
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.pack_attach
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.pack_product
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.split_product
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.pack_pair
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
