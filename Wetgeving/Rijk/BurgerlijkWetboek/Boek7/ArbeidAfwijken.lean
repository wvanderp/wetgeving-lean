import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 10: hoe dwingend een bepaling over de arbeidsovereenkomst is

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Titel 10 zegt telkens per artikel, en soms per lid, of partijen iets anders mogen afspreken, waarin dat moet staan en wat er met een verkeerd beding gebeurt. Hier staat alleen de vorm van zo'n bepaling (`Arbeidsdwang`); elk artikel vult
haar zelf in, naast de regel waar zij bij hoort.

Gekozen lezing: "bij schriftelijke overeenkomst" is de overeenkomst tussen deze werkgever en deze werknemer. Een collectieve arbeidsovereenkomst valt daar niet onder, want de wet noemt haar steeds apart (zie art. 7:638 lid 2, dat beide naast elkaar
noemt). Andere lezing: ook een collectieve arbeidsovereenkomst is een schriftelijke overeenkomst.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Waar een afspraak die van titel 10 afwijkt, in staat. -/
@[artikel "7:638" 2]
inductive Afspraakbron where
  | mondeling
  /-- "bij schriftelijke overeenkomst": tussen de werkgever en de werknemer. -/
  | schriftelijk
  /-- "bij collectieve arbeidsovereenkomst" -/
  | cao
  /-- "bij regeling door of namens een daartoe bevoegd bestuursorgaan" -/
  | bestuursorgaan
  deriving DecidableEq, Repr

/-- De wet laat een afwijking ten nadele van de werknemer vaak alleen toe in een cao of in een regeling door of namens een daartoe bevoegd bestuursorgaan. -/
@[artikel "7:634" 3, artikel "7:652" 7]
def collectieveBronnen : List Afspraakbron := [.cao, .bestuursorgaan]

/-- Hoe dwingend een bepaling van titel 10 is. -/
inductive Arbeidsdwang where
  /-- Partijen mogen iets anders afspreken. -/
  | regelend
  /-- Niet ten nadele van de werknemer, behalve in een van de bronnen `in_`. `gevolg`: wat de wet zelf over een verkeerd beding zegt; zegt zij niets (`none`), dan beschermt de bepaling één partij en beslist art. 3:40 lid 2. -/
  | tenNadeleAlleen (in_ : List Afspraakbron) (gevolg : Option Geldigheid)
  /-- Geen enkele afwijking, ook niet in het voordeel van de werknemer. -/
  | dwingend (gevolg : Option Geldigheid)
  deriving DecidableEq, Repr

/-- Van een bepaling kan nooit "ten nadele van de werknemer" worden afgeweken, en de wet noemt zelf geen gevolg. -/
@[artikel "7:625" 2, artikel "7:626" 5, artikel "7:645", artikel "7:656" 6]
def Arbeidsdwang.nooitTenNadele : Arbeidsdwang := .tenNadeleAlleen [] none

/-- Het gevolg voor een beding dat afwijkt. -/
@[artikel "7:628" 10, artikel "7:633" 3, artikel "7:645"]
def Arbeidsdwang.beding (d : Arbeidsdwang) (bron : Afspraakbron) (tenNadele : Bool) : Geldigheid := match d with
  | .regelend => .geldig
  | .tenNadeleAlleen in_ g =>
    let uitWet := halfdwingend tenNadele (in_.contains bron)
    if uitWet == .geldig then .geldig else g.getD uitWet
  | .dwingend g => g.getD (({} : Wetsstrijd).gevolg .meerzijdig)

/-- **Wat de werknemer meer geeft, is altijd geldig**, tenzij de wet elke afwijking verbiedt. -/
theorem Arbeidsdwang.inVoordeel (in_ : List Afspraakbron) (g : Option Geldigheid) (b : Afspraakbron) :
    (Arbeidsdwang.tenNadeleAlleen in_ g).beding b false = .geldig ∧ Arbeidsdwang.regelend.beding b false = .geldig ∧ (Arbeidsdwang.dwingend none).beding b false = .nietig := by
  refine ⟨?_, rfl, rfl⟩
  simp [Arbeidsdwang.beding, halfdwingend]

/-- **Zwijgt de wet over het gevolg, dan is een nadelig beding vernietigbaar; noemt zij "nietig", dan is het dat.** Een bron die de wet toelaat, maakt het beding geldig; een andere bron niet. -/
theorem Arbeidsdwang.tenNadele (in_ : List Afspraakbron) (b : Afspraakbron) :
    (Arbeidsdwang.tenNadeleAlleen in_ none).beding b true = (if in_.contains b then .geldig else .vernietigbaar) ∧
    (Arbeidsdwang.tenNadeleAlleen in_ (some .nietig)).beding b true = (if in_.contains b then .geldig else .nietig) ∧
    Arbeidsdwang.nooitTenNadele.beding b true = .vernietigbaar := by
  refine ⟨?_, ?_, by cases b <;> decide⟩ <;> cases h : in_.contains b <;> simp only [Arbeidsdwang.beding, h] <;> decide

/-- **Wat alleen in een cao mag, kan de werkgever niet met de werknemer zelf afspreken**, ook niet op papier. -/
theorem collectieveBronnen_nietIndividueel (g : Option Geldigheid) : (Arbeidsdwang.tenNadeleAlleen collectieveBronnen g).beding .cao true = .geldig ∧
    (Arbeidsdwang.tenNadeleAlleen collectieveBronnen g).beding .bestuursorgaan true = .geldig ∧
    (Arbeidsdwang.tenNadeleAlleen collectieveBronnen none).beding .schriftelijk true = .vernietigbaar ∧
    (Arbeidsdwang.tenNadeleAlleen collectieveBronnen none).beding .mondeling true = .vernietigbaar := ⟨rfl, rfl, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
