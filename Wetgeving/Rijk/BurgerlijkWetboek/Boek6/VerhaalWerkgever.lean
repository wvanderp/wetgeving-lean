import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ZiekteEnOntslag

/-!
# Burgerlijk Wetboek Boek 6: loondoorbetaling na letsel (art. 6:107a)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Bedragen in centen. De plicht om loon door te betalen (art. 7:629 lid 1) is nog niet uitgewerkt en is hier invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De loonschade van een gekwetste werknemer (art. 6:107a). -/
@[artikel "6:107a" 1, artikel "6:107a" 2]
structure Loonschade where
  /-- Lid 2: wat de aansprakelijke zou moeten betalen als er geen plicht tot loondoorbetaling was. Hierin zit zijn hele verweer tegen de gekwetste, zoals eigen schuld (lid 3, tweede zin). -/
  zonderDoorbetaling : Nat
  /-- Het loon dat de werkgever verplicht doorbetaalt (art. 7:629 lid 1 of de arbeidsovereenkomst). -/
  doorbetaald : Nat
  deriving DecidableEq, Repr

/-- Art. 6:107a lid 1: bij de vergoeding aan de gekwetste houdt de rechter rekening met zijn aanspraak op loon. -/
@[artikel "6:107a" 1]
def Loonschade.voorGekwetste (l : Loonschade) : Nat := l.zonderDoorbetaling - l.doorbetaald

/-- Art. 6:107a lid 2: het loon dat de werkgever kan verhalen: hoogstens wat de aansprakelijke zonder loondoorbetaling had moeten betalen, min wat hij de gekwetste betaalt. -/
@[artikel "6:107a" 2]
def Loonschade.voorWerkgever (l : Loonschade) : Nat := min l.doorbetaald (l.zonderDoorbetaling - l.voorGekwetste)

/-- **De loondoorbetaling maakt het voor de aansprakelijke niet duurder en niet goedkoper.** Wat hij aan de gekwetste en de werkgever samen betaalt, is precies wat hij de gekwetste anders had betaald. -/
theorem art6_107a_civielPlafond (l : Loonschade) : l.voorGekwetste + l.voorWerkgever = l.zonderDoorbetaling := by
  unfold Loonschade.voorWerkgever Loonschade.voorGekwetste; omega

/-- **Bij half eigen schuld haalt de werkgever niet al zijn loon terug.** Loon € 2.000, waarvan de aansprakelijke de helft moet dragen: € 1.000 voor de werkgever en niets meer voor de werknemer. -/
theorem art6_107a_eigenSchuld : let l : Loonschade := ⟨100000, 200000⟩
    l.voorWerkgever = 100000 ∧ l.voorGekwetste = 0 := by decide

/-- Wie de aansprakelijke is (art. 6:107a lid 4). -/
@[artikel "6:107a" 4]
inductive Schadeveroorzaker where
  | buitenstaander
  /-- Een werknemer. -/
  | werknemer (opzetOfBewusteRoekeloosheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:107a lid 2–4: wat de werkgever kan verhalen: het loon van lid 2 en de redelijke kosten van de re-integratie die art. 7:658a hem oplegt. Van een werknemer alleen bij opzet of bewuste roekeloosheid. `verweerReintegratie`: het deel van
die kosten dat afvalt door een verweer dat ook tegen de gekwetste had gewerkt. -/
@[artikel "6:107a" 2, artikel "6:107a" 3, artikel "6:107a" 4]
def Loonschade.verhaal (l : Loonschade) (wie : Schadeveroorzaker) (z : Ziektegeval) (redelijkeKosten verweerReintegratie : Nat) : Nat := match wie with
  | .werknemer false => 0
  | _ => l.voorWerkgever + if z.taak.isEmpty then 0 else redelijkeKosten - verweerReintegratie

vereist BurgerlijkWetboek art "7:629" lid 1 voor Loonschade omdat "art. 6:107a lid 1 en 2: de plicht om loon door te betalen bij ziekte"

/-- **Een collega die een ongeluk veroorzaakt, hoeft de baas het loon van de zieke niet te betalen**, tenzij hij het opzettelijk of bewust roekeloos deed. Een buitenstaander betaalt altijd. -/
theorem art6_107a_lid4_collega (l : Loonschade) (z : Ziektegeval) (k v : Nat) : l.verhaal (.werknemer false) z k v = 0 ∧ l.verhaal (.werknemer true) z k v = l.verhaal .buitenstaander z k v := ⟨rfl, rfl⟩

/-- **Kosten van re-integratie tellen alleen als de werkgever ze volgens art. 7:658a moest maken.** Is de werknemer niet verhinderd zijn eigen werk te doen, dan kan de werkgever alleen het loon verhalen. -/
theorem art6_107a_lid3_reintegratie (l : Loonschade) (k : Nat) : l.verhaal .buitenstaander { ziekVoorEigenWerk := true } k 0 = l.voorWerkgever + k ∧
    l.verhaal .buitenstaander { ziekVoorEigenWerk := false } k 0 = l.voorWerkgever := by
  simp [Loonschade.verhaal, Ziektegeval.taak]

end Wetgeving.BurgerlijkWetboek
