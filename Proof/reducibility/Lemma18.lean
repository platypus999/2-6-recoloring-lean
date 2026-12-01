import reducibility.PeelCases
import reducibility.joins.Case15
import reducibility.joins.Case16
import reducibility.joins.Case23
import reducibility.joins.Case24
import reducibility.joins.Case25
import reducibility.joins.Case26
import reducibility.joins.Case27
import reducibility.joins.Case28
import reducibility.joins.Case29
import reducibility.joins.Case30
import reducibility.joins.Case31
import reducibility.joins.Case35
import reducibility.joins.Case38
import reducibility.joins.Case39
import reducibility.joins.Case40

namespace Recolor.Catalog

/-- Lemma 18 of the submitted paper: every one of the 43 Definition 17 patches
satisfies all three conditions in Definition 15 for every six-color ring assignment. -/
theorem lemma18 (spec : Nat × List Nat) (hs : spec ∈ Discharging.catalog) :
    (build spec).patch.Reducible := by
  simp only [Discharging.catalog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst spec; exact Peel.case01_reducible
  · subst spec; exact Peel.case02_reducible
  · subst spec; exact Peel.case03_reducible
  · subst spec; exact Peel.case04_reducible
  · subst spec; exact Peel.case05_reducible
  · subst spec; exact Peel.case06_reducible
  · subst spec; exact Peel.case07_reducible
  · subst spec; exact Peel.case08_reducible
  · subst spec; exact Peel.case09_reducible
  · subst spec; exact Peel.case10_reducible
  · subst spec; exact Peel.case11_reducible
  · subst spec; exact Peel.case12_reducible
  · subst spec; exact Peel.case13_reducible
  · subst spec; exact Peel.case14_reducible
  · subst spec; exact Peel.Joins.Case15.reducible
  · subst spec; exact Peel.Joins.Case16.reducible
  · subst spec; exact Peel.case17_reducible
  · subst spec; exact Peel.case18_reducible
  · subst spec; exact Peel.case19_reducible
  · subst spec; exact Peel.case20_reducible
  · subst spec; exact Peel.case21_reducible
  · subst spec; exact Peel.case22_reducible
  · subst spec; exact Peel.Joins.Case23.reducible
  · subst spec; exact Peel.Joins.Case24.reducible
  · subst spec; exact Peel.Joins.Case25.reducible
  · subst spec; exact Peel.Joins.Case26.reducible
  · subst spec; exact Peel.Joins.Case27.reducible
  · subst spec; exact Peel.Joins.Case28.reducible
  · subst spec; exact Peel.Joins.Case29.reducible
  · subst spec; exact Peel.Joins.Case30.reducible
  · subst spec; exact Peel.Joins.Case31.reducible
  · subst spec; exact Peel.case32_reducible
  · subst spec; exact Peel.case33_reducible
  · subst spec; exact Peel.case34_reducible
  · subst spec; exact Peel.Joins.Case35.reducible
  · subst spec; exact Peel.case36_reducible
  · subst spec; exact Peel.case37_reducible
  · subst spec; exact Peel.Joins.Case38.reducible
  · subst spec; exact Peel.Joins.Case39.reducible
  · subst spec; exact Peel.Joins.Case40.reducible
  · subst spec; exact Peel.case41_reducible
  · subst spec; exact Peel.case42_reducible
  · subst spec; exact Peel.case43_reducible

#print axioms lemma18

end Recolor.Catalog
