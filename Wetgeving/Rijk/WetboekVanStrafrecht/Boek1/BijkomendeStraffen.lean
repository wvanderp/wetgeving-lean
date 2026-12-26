import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straftoemeting
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Geldsancties

/-!
# Wetboek van Strafrecht, Boek 1, titel II: bijkomende straffen (art. 28–36)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 28–31: ontzetting van rechten -/

/-- Art. 28 lid 1: de rechten waarvan iemand kan worden ontzet. -/
@[artikel "28" 1]
inductive Recht where
  /-- 1° -/ | ambten
  /-- 2° -/ | gewapendeMacht
  /-- 3°: kiezen en gekozen worden voor algemeen vertegenwoordigende organen. -/ | kiesrecht
  /-- 4° -/ | raadsmanOfBewindvoerder
  /-- 5° -/ | beroep
  deriving DecidableEq, Repr

/-- Het nummer in art. 28 lid 1. -/
@[artikel "28" 1]
def Recht.nummer : Recht → Nat
  | .ambten => 1 | .gewapendeMacht => 2 | .kiesrecht => 3 | .raadsmanOfBewindvoerder => 4 | .beroep => 5

/-- Een ontzetting die de rechter overweegt. -/
structure Ontzetting where
  recht : Recht
  /-- De wet noemt ontzetting van dit recht bij het misdrijf (Boek 2). -/
  bijDeWetGenoemd : Bool := false
  /-- Art. 29: een ambtsmisdrijf, schending van een bijzondere ambtsplicht, of gebruik van macht, gelegenheid of middel
  uit het ambt. -/
  ambtsverband : Bool := false
  /-- Lid 3: de opgelegde gevangenisstraf in dagen; levenslang is `none`. -/
  gevangenisstraf : Option Nat := some 0
  /-- Lid 2: een rechter of ambtenaar die voor het leven of voor bepaalde tijd is aangesteld, en het gaat om dat ambt. -/
  benoemdVoorLeven : Bool := false
  /-- Lid 2: een andere wet regelt dat dit geval tot ontzetting uit dat ambt leidt. -/
  bijzondereWet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 28 en 29: kan de rechter de ontzetting uitspreken? Voor ambten en de gewapende macht is art. 29 een eigen grond.
Voor het kiesrecht is ten minste een jaar gevangenisstraf nodig. -/
@[artikel "28" 1, artikel "28" 2, artikel "28" 3, artikel "29"]
def Ontzetting.mogelijk (o : Ontzetting) : Bool :=
  (o.bijDeWetGenoemd || (o.ambtsverband && (o.recht == .ambten || o.recht == .gewapendeMacht))) &&
    (o.recht != .kiesrecht || o.gevangenisstraf.all fun d => decide (jaar 1 ≤ d)) &&
    (!(o.benoemdVoorLeven && o.recht == .ambten) || o.bijzondereWet)

/-- Een ambtsmisdrijf alleen kost niemand het kiesrecht. -/
theorem Ontzetting.ambtsmisdrijfGeenKiesrecht (o : Ontzetting) (h : o.recht = .kiesrecht) (hw : o.bijDeWetGenoemd = false) :
    o.mogelijk = false := by simp [Ontzetting.mogelijk, h, hw]

/-- Art. 28 lid 4: toezicht door de reclassering kan alleen bij ambten en beroepen. -/
@[artikel "28" 4]
def art28_lid4_toezicht : Recht → Bool
  | .ambten | .beroep => true
  | _ => false

/-- Art. 31 lid 1: de kortste en langste duur van de ontzetting, in dagen. `none`: voor het leven. -/
@[artikel "31" 1]
inductive Ontzettingsduur where
  | levenslang
  | tussen (kortst langst : Nat)
  deriving DecidableEq, Repr

/-- De hoofdstraf naast een ontzetting; `none` is afzonderlijke oplegging (art. 31 lid 1 onder 5°). Naast een vervangende hechtenis of een
andere bijkomende straf alleen noemt de wet geen duur; de uitkomst is dan `none`. -/
@[artikel "31" 1]
def art31_lid1_duur : Option OpgelegdeStraf → Option Ontzettingsduur
  | some .levenslang => some .levenslang
  | some (.gevangenisstraf d) | some (.hechtenis d) => some (.tussen (d + jaar 2) (d + jaar 5))
  | some (.taakstraf _) | some (.geldboete _) | none => some (.tussen (jaar 2) (jaar 5))
  | some (.vervangendeHechtenis _) | some .bijkomend => none

/-- **Naast een taakstraf duurt een ontzetting even lang als naast een boete, en korter dan naast elke celstraf.** Tot 1 januari 2026 noemde
art. 31 de taakstraf niet en ontbrak de duur. -/
theorem art31_taakstraf (u e d : Nat) (hd : 0 < d) :
    art31_lid1_duur (some (.taakstraf u)) = art31_lid1_duur (some (.geldboete e)) ∧
    ∃ kort lang kort' lang', art31_lid1_duur (some (.taakstraf u)) = some (.tussen kort lang) ∧
      art31_lid1_duur (some (.gevangenisstraf d)) = some (.tussen kort' lang') ∧ kort < kort' ∧ lang < lang' :=
  ⟨rfl, _, _, _, _, rfl, rfl, by omega, by omega⟩

/-- Wie alleen een taakstraf krijgt, houdt zijn kiesrecht, ook als de wet ontzetting bij het misdrijf noemt (art. 28 lid 3). -/
theorem art31_taakstrafKiesrecht (o : Ontzetting) (h : o.recht = .kiesrecht) (hg : o.gevangenisstraf = some 0) : o.mogelijk = false := by
  simp [Ontzetting.mogelijk, h, hg, jaar, maand]

/-- Art. 31 lid 2: op welke dag de ontzetting ingaat: voor het kiesrecht als de veroordeling onherroepelijk is, anders als
de uitspraak ten uitvoer kan worden gelegd. -/
@[artikel "31" 2]
def art31_lid2_ingang (r : Recht) (onherroepelijkOp uitvoerbaarOp : Nat) : Nat :=
  if r == .kiesrecht then onherroepelijkOp else uitvoerbaarOp

/-! ## Art. 33–34: verbeurdverklaring -/

/-- Wat een voorwerp met het feit te maken heeft. Art. 33a lid 1 en 36c kennen vijf gelijke banden; bij verbeurdverklaring
geldt de eerste alleen voor een voorwerp dat de veroordeelde toebehoort of ten goede komt. -/
@[artikel "33a" 1, artikel "36c"]
inductive Voorwerpband where
  /-- a: geheel of grotendeels uit of door het feit verkregen. -/
  | verkregen
  /-- b: met betrekking tot het voorwerp is het feit begaan. -/
  | onderwerp
  /-- c: met behulp ervan is het feit begaan of voorbereid. -/
  | hulpmiddel
  /-- d: met behulp ervan is de opsporing belemmerd. -/
  | opsporingBelemmerd
  /-- e: tot het begaan van het misdrijf gemaakt of bestemd. -/
  | bestemd
  deriving DecidableEq, Repr

/-- Van wie het voorwerp is (art. 33a lid 1 onder a en lid 2). -/
inductive Eigenaar where
  | veroordeelde
  /-- Van een ander. `wistOfKonVermoeden`: die kende de herkomst of het gebruik of kon die redelijkerwijs vermoeden.
  `voordeelVeroordeelde`: de veroordeelde kan het geheel of ten dele voor zichzelf gebruiken. -/
  | ander (wistOfKonVermoeden voordeelVeroordeelde : Bool)
  | onbekend (voordeelVeroordeelde : Bool)
  deriving DecidableEq, Repr

/-- Art. 33 lid 1 en 33a lid 1–3: kan het voorwerp, of een recht erop (`zakelijkOfPersoonlijkRecht`, onder f), verbeurd worden
verklaard? Bij onbekende eigenaar kan dat voor een voorwerp (lid 2 onder b), maar niet voor een recht (lid 3). -/
@[artikel "33" 1, artikel "33a" 1, artikel "33a" 2, artikel "33a" 3]
def art33a_vatbaar (veroordeeld : Bool) (band : Voorwerpband) (e : Eigenaar) (zakelijkOfPersoonlijkRecht : Bool := false) :
    Bool :=
  veroordeeld && match e with
    | .veroordeelde => true
    | .ander wist voordeel => wist && (band != .verkregen || voordeel)
    | .onbekend voordeel => !zakelijkOfPersoonlijkRecht && (band != .verkregen || voordeel)

/-- Een voorwerp van iemand die van niets wist, kan niet verbeurd worden verklaard. -/
theorem art33a_onwetendeDerde (v : Bool) (b : Voorwerpband) (voordeel r : Bool) :
    art33a_vatbaar v b (.ander false voordeel) r = false := by cases v <;> simp [art33a_vatbaar]

/-- Art. 33a lid 4 (en 36e lid 6 en 46 lid 5): "voorwerpen" zijn alle zaken en alle vermogensrechten. -/
@[artikel "33a" 4, artikel "36e" 6, artikel "46" 5]
inductive Voorwerp where
  | zaak
  | vermogensrecht
  deriving DecidableEq, Repr

/-- Art. 33b: de verpakking gaat mee, tenzij de rechter anders bepaalt. -/
@[artikel "33b"]
def art33b_verpakkingMee (rechterBepaaltAnders : Bool) : Bool := !rechterBepaaltAnders

/-- Art. 33 lid 2 en 33c: wat de staat moet vergoeden. Bracht het voorwerp meer op dan het vastgestelde bedrag, dan kan de
rechter het verschil laten vergoeden (lid 1). Hij moet dat doen, of een tegemoetkoming geven, als iemand anders
onevenredig wordt getroffen (lid 2). -/
@[artikel "33" 2, artikel "33c" 1, artikel "33c" 2, artikel "33c" 3]
def art33c_vergoeding (opbrengst vastgesteld tegemoetkoming : Nat) (bevolen onevenredig : Bool) : Nat :=
  let verschil := if bevolen then opbrengst - vastgesteld else 0
  if onevenredig then max verschil tegemoetkoming else verschil

/-- Art. 34: voor niet in beslag genomen voorwerpen wordt een bedrag geschat. De veroordeelde levert ze uit of betaalt dat
bedrag; anders volgt vervangende hechtenis volgens art. 24c. Een gedeelte betalen verkort haar naar evenredigheid (art. 6:4:7 Wetboek van
Strafvordering). -/
@[artikel "34" 1, artikel "34" 2, artikel "34" 3]
def art34_vervangend (uitgeleverd : Bool) (geschat betaald : Nat) : Option Nat :=
  if uitgeleverd || geschat ≤ betaald then none
  else (art24c_vervangendMaximum .natuurlijkPersoon geschat).map fun dagen => WetboekVanStrafvordering.art6_4_7_hechtenis dagen geschat betaald 0

/-- Art. 34 lid 3: wat na twee vergeefse aanmaningen moet worden betaald, in eurocent, met de verhogingen van art. 6:4:2 Wetboek van
Strafvordering. -/
@[artikel "34" 3]
def art34_lid3_naAanmaningen (geschat : Nat) : Nat := ({ hoofdsom := 100 * geschat } : WetboekVanStrafvordering.Geldsanctie).naTweedeTermijn

/-- Een niet ingeleverd voorwerp van € 1.000 kost na twee aanmaningen € 1.224. Wie de helft betaalt, halveert de hechtenis. -/
example : art34_lid3_naAanmaningen 1000 = 122400 ∧ art34_vervangend false 1000 0 = some 40 ∧ art34_vervangend false 1000 500 = some 20 := by decide

/-- Art. 36: gelast de rechter openbaarmaking, dan bepaalt hij de wijze en schat hij de kosten. Is de last volledig? -/
@[artikel "36" 1, artikel "36" 2]
def art36_volledig (wetLaatToe wijzeBepaald : Bool) (geschatteKosten : Option Nat) : Bool :=
  wetLaatToe && wijzeBepaald && geschatteKosten.isSome

end Wetgeving.WetboekVanStrafrecht
