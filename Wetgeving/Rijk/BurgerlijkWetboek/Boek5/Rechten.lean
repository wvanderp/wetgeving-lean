import Basis.Verwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEnPacht

/-!
# Burgerlijk Wetboek: zakelijke en persoonlijke rechten op een zaak

Bronnen, geldend op 9 februari 2024: Boek 5 (BWBR0005288, toestand 1 januari 2024), art. 5:1,
5:20, 5:70, 5:85, 5:101 en 5:106; Boek 3 (BWBR0005291, toestand 25 juni 2023), art. 3:8, 3:201,
3:226 en 3:227; Boek 7 en 7A via `Boek7/HuurEnPacht`.

APV 1:1 noemt "rechthebbende": wie zeggenschap over een zaak heeft krachtens een zakelijk of
persoonlijk recht. Het BW definieert die twee woorden niet. Uitgangspunten:
* **zakelijk**: eigendom (5:1) en de beperkte rechten op een zaak. Erfpacht (5:85) en opstal
  (5:101) noemt de wet zelf "een zakelijk recht"; de andere zijn afgeleid uit de eigendom (3:8).
* **persoonlijk**: het gebruiksrecht uit een overeenkomst: huur, pacht, bruikleen.
* Of een recht zeggenschap (bevoegdheid tot gebruik) geeft, volgt uit de omschrijving in de wet.
  Pand en hypotheek strekken alleen tot verhaal (3:227) en geven die niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De rechten op een zaak die de wet noemt. -/
inductive Recht where
  /-- Art. 5:1. -/
  | eigendom
  /-- Art. 5:70: last op het dienende erf ten behoeve van het heersende erf. -/
  | erfdienstbaarheid
  /-- Art. 5:85. -/
  | erfpacht
  /-- Art. 5:101. -/
  | opstal
  /-- Art. 5:106 lid 4: aandeel met de bevoegdheid tot uitsluitend gebruik van een gedeelte. -/
  | appartementsrecht
  /-- Art. 3:201. -/
  | vruchtgebruik
  /-- Art. 3:226: recht van gebruik of bewoning. -/
  | gebruikOfBewoning
  /-- Art. 3:227: op een niet-registergoed. -/
  | pand
  /-- Art. 3:227: op een registergoed. -/
  | hypotheek
  /-- Art. 7:201. -/
  | huur
  /-- Art. 7:311. -/
  | pacht
  /-- Art. 7A:1777. -/
  | bruikleen
  deriving DecidableEq, Repr

inductive Rechtssoort where
  | zakelijk
  | persoonlijk
  deriving DecidableEq, Repr

/-- Zakelijk of persoonlijk (zie de uitgangspunten bovenaan). -/
def Recht.soort : Recht → Rechtssoort
  | .huur | .pacht | .bruikleen => .persoonlijk
  | _ => .zakelijk

/-- Art. 3:8: een beperkt recht is afgeleid uit een meer omvattend recht. -/
@[artikel "3:8"]
def art3_8_beperkt : Recht → Bool
  | .erfdienstbaarheid | .erfpacht | .opstal | .vruchtgebruik | .gebruikOfBewoning | .pand
  | .hypotheek => true
  | _ => false

/-- De omschrijving van het recht geeft bevoegdheid tot gebruik van de zaak zelf: 5:1 lid 2,
5:85 lid 1, 5:101 lid 1, 5:106 lid 4, 3:201, 3:226, 7:201, 7:311 en 7A:1777. Een
erfdienstbaarheid is een last en geeft niet als zodanig zeggenschap over het dienende erf;
pand en hypotheek strekken tot verhaal. -/
def Recht.geeftGebruik : Recht → Bool
  | .erfdienstbaarheid | .pand | .hypotheek => false
  | _ => true

/-- Op welke zaken het recht kan rusten. Erfdienstbaarheid, erfpacht, opstal en pacht vereisen
een onroerende zaak (5:70, 5:85, 5:101, 7:311); het appartementsrecht een gebouw of stuk grond
(5:106 lid 1–2). Bij pand en hypotheek beslist of het goed een registergoed is (3:227); voor
zaken volstaat hier dat het om een zaak gaat. -/
def Recht.mogelijkOp (r : Recht) (o : Object) : Bool :=
  match r with
  | .erfdienstbaarheid | .erfpacht | .opstal | .pacht | .appartementsrecht => art3_3_onroerend o
  | _ => art3_2a_zaakbepalingenGelden o

/-- **Koppelpunt APV 1:1 "rechthebbende"**: het recht verschaft zeggenschap over dit object,
en zo ja, van welke soort. `none`: geen rechthebbende krachtens dit recht. -/
def rechtsgrondVanZeggenschap (r : Recht) (o : Object) : Option Rechtssoort :=
  if r.geeftGebruik && r.mogelijkOp o then some r.soort else none

theorem hypotheekhouder_geenZeggenschap (o : Object) :
    rechtsgrondVanZeggenschap .hypotheek o = none := by
  simp [rechtsgrondVanZeggenschap, Recht.geeftGebruik]

theorem eigenaarEnHuurder_zeggenschap :
    rechtsgrondVanZeggenschap .eigendom voorbeeldWoning = some .zakelijk ∧
    rechtsgrondVanZeggenschap .huur voorbeeldWoning = some .persoonlijk := by decide

/-- Een losse kraam kan worden verhuurd, maar niet verpacht of in erfpacht gegeven. -/
example : (rechtsgrondVanZeggenschap .huur voorbeeldKraam).isSome = true ∧
    rechtsgrondVanZeggenschap .pacht voorbeeldKraam = none ∧
    rechtsgrondVanZeggenschap .erfpacht voorbeeldKraam = none := by decide

/-- **Koppelpunt APV 4:9a**: "de grondeigenaar of degene die een recht op gebruik van de grond
heeft". -/
def grondeigenaarOfGebruiksgerechtigde (r : Recht) (o : Object) : Bool :=
  o.grond && (rechtsgrondVanZeggenschap r o).isSome

/-- **Koppelpunt APV 5:33 lid 3 onder d**: "de zakelijk gerechtigden, huurders en pachters van
percelen". Anders dan bij "rechthebbende" vraagt de tekst geen zeggenschap; een zakelijk recht
zonder gebruik (erfdienstbaarheid, hypotheek) telt dus mee, bruikleen niet. -/
def zakelijkGerechtigdeHuurderOfPachter (r : Recht) (perceel : Object) : Bool :=
  r.mogelijkOp perceel && (r.soort == .zakelijk || r == .huur || r == .pacht)

/-- De bruiklener is rechthebbende (APV 1:1), maar valt niet onder APV 5:33 lid 3 onder d. Bij de
gerechtigde tot een erfdienstbaarheid is het andersom. -/
theorem bruikleen_en_erfdienstbaarheid_verschillen :
    (rechtsgrondVanZeggenschap .bruikleen voorbeeldPerceel).isSome = true ∧
    zakelijkGerechtigdeHuurderOfPachter .bruikleen voorbeeldPerceel = false ∧
    rechtsgrondVanZeggenschap .erfdienstbaarheid voorbeeldPerceel = none ∧
    zakelijkGerechtigdeHuurderOfPachter .erfdienstbaarheid voorbeeldPerceel = true := by decide

/-- Art. 5:20 lid 1: wat de eigendom van de grond omvat. -/
@[artikel "5:20" 1]
inductive Art5_20_Onderdeel where
  | bovengrond | aardlagen | opgekomenGrondwater
  | waterZonderOpenGemeenschap
  /-- Onder e: duurzaam verenigd, en geen bestanddeel van eens anders onroerende zaak. -/
  | gebouwOfWerk (duurzaamVerenigd bestanddeelVanAnderZaak : Bool)
  | verenigdeBeplanting
  deriving DecidableEq, Repr

/-- Art. 5:20 lid 1, "voor zover de wet niet anders bepaalt" (bijvoorbeeld bij een opstalrecht,
art. 5:101, of een net, lid 2). -/
@[artikel "5:20" 1]
def art5_20_lid1_vanGrondeigenaar (wetBepaaltAnders : Bool) : Art5_20_Onderdeel → Bool
  | .gebouwOfWerk duurzaam vanAnder => !wetBepaaltAnders && duurzaam && !vanAnder
  | _ => !wetBepaaltAnders

end Wetgeving.BurgerlijkWetboek
