import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.Comptabiliteitswet2016.H01.Begrippen

/-!
# Comptabiliteitswet 2016, hoofdstuk 6: toezicht van ministers op geld buiten het Rijk (art. 6.1–6.5 en 6.9)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Wie onder toezicht staat (art. 6.1) -/

/-- In welke vorm iemand geld ontvangt (art. 6.1, 7.24 en 7.28). -/
@[artikel "6.1", artikel "7.24", artikel "7.28"]
inductive Rechtsvorm where
  | rechtspersoon | commanditaireVennootschap | vennootschapOnderFirma
  | natuurlijkPersoon (beroepOfBedrijf : Bool)
  /-- Een maatschap heeft geen rechtspersoonlijkheid en wordt niet genoemd. -/
  | maatschap
  deriving DecidableEq, Repr

/-- Art. 6.1, 7.24 en 7.28: noemt de wet deze vorm? -/
@[artikel "6.1", artikel "7.24", artikel "7.28"]
def Rechtsvorm.genoemd : Rechtsvorm → Bool
  | .rechtspersoon | .commanditaireVennootschap | .vennootschapOnderFirma => true
  | .natuurlijkPersoon b => b
  | .maatschap => false

/-- Het geld dat iemand direct, indirect of voorwaardelijk ontving (art. 6.1). -/
@[artikel "6.1"]
inductive Overheidssteun where
  /-- a onder 1°: subsidie, lening, garantie of bijdrage in natura uit de rijksbegroting. -/
  | rijk
  /-- a onder 2°: een fiscale tegemoetkoming voor onderzoek, energie, milieu of huurwoningen; `verklaringOfAanwijzing`: van de minister. -/
  | fiscaal (verklaringOfAanwijzing : Bool)
  /-- b: subsidie, lening of garantie uit de EU-begroting; `lidstaatMoetToezien`. -/
  | europees (lidstaatMoetToezien : Bool)
  deriving DecidableEq, Repr

/-- Art. 6.1 onder a en b: houdt de minister toezicht op deze ontvanger? -/
@[artikel "6.1"]
def Overheidssteun.toezicht (s : Overheidssteun) (v : Rechtsvorm) : Bool :=
  v.genoemd && match s with
    | .rijk => true
    | .fiscaal b | .europees b => b

/-- Art. 6.1 onder c: ook zonder steun, bij een rechtspersoon met een wettelijke taak. -/
@[artikel "6.1"]
def onderToezicht (o : Organisatie) (vorm : Rechtsvorm) (steun : List Overheidssteun) : Bool := o.metWettelijkeTaak || steun.any (·.toezicht vorm)

/-- **Wie privé subsidie krijgt, bijvoorbeeld voor zonnepanelen, staat niet onder dit toezicht; een zzp'er wel.** Een maatschap van artsen wordt niet genoemd, een vennootschap onder firma wel. -/
theorem toezicht_wie (s : Overheidssteun) (v : Rechtsvorm) (o : Organisatie) : Overheidssteun.rijk.toezicht (.natuurlijkPersoon false) = false ∧ Overheidssteun.rijk.toezicht (.natuurlijkPersoon true) = true ∧ s.toezicht .maatschap = false ∧ Overheidssteun.rijk.toezicht .vennootschapOnderFirma = true ∧
    (Overheidssteun.fiscaal false).toezicht v = false ∧ (Overheidssteun.europees false).toezicht v = false ∧ onderToezicht o v [] = o.metWettelijkeTaak ∧ onderToezicht o .rechtspersoon [.rijk] = true ∧ Overheidssteun.rijk.toezicht .commanditaireVennootschap = true := by
  refine ⟨rfl, rfl, ?_, rfl, by simp [Overheidssteun.toezicht], by simp [Overheidssteun.toezicht], by simp [onderToezicht], ?_, rfl⟩
  · cases s <;> rfl
  · simp [onderToezicht, Overheidssteun.toezicht, Rechtsvorm.genoemd]

/-- Waarop het toezicht is gericht (art. 6.2). -/
@[artikel "6.2"]
inductive Toezichtdoel where
  /-- a: de voorwaarden bij het geld. -/
  | voorwaarden
  /-- b: de verplichting die de EU aan Nederland oplegt. -/
  | plichtLidstaat
  /-- c: doelmatige en doeltreffende uitvoering van de wettelijke taak, en de voorwaarden aan het beheer. -/
  | uitvoeringTaak
  deriving DecidableEq, Repr

/-- Art. 6.2: het doel, naar de grond van het toezicht. `none`: alleen een wettelijke taak. -/
@[artikel "6.2"]
def toezichtdoel : Option Overheidssteun → Toezichtdoel
  | some .rijk | some (.fiscaal _) => .voorwaarden
  | some (.europees _) => .plichtLidstaat
  | none => .uitvoeringTaak

/-- **Of een bedrijf zijn subsidie nuttig besteedt, is geen onderwerp van dit toezicht, alleen of het zich aan de voorwaarden houdt.** Bij een instelling met een wettelijke taak kijkt de minister wel naar doelmatigheid. -/
theorem toezichtdoel_doelmatig (s : Option Overheidssteun) : toezichtdoel s = .uitvoeringTaak ↔ s = none := by
  rcases s with _ | _ | b | b <;> simp [toezichtdoel]

/-! ## Bevoegdheden (art. 6.3–6.5) -/

/-- Stappen van het toezicht (art. 6.3 lid 1–5 en 6.4). -/
@[artikel "6.3" 1, artikel "6.3" 2, artikel "6.3" 3, artikel "6.3" 4, artikel "6.3" 5, artikel "6.4"]
inductive Toezichtstap where
  /-- Lid 1: jaarstukken, verantwoordingen en accountantsverslagen opvragen. -/
  | stukkenOpvragen
  /-- Lid 2: doorvragen; `aanleiding`: de stukken geven daar reden voor. -/
  | nadereInlichtingen (aanleiding : Bool)
  /-- Lid 3: onderzoek aan de hand van de administratie. -/
  | administratieonderzoek
  /-- Lid 4: alles onderzoeken bij alle onderdelen; `nodig` en lid 6: `onderAccountant`. -/
  | volledigOnderzoek (nodig onderAccountant : Bool)
  /-- Lid 5: de dossiers van de accountant inzien. -/
  | accountantsdossier
  /-- Art. 6.4: onderzoek bij wie de administratie in opdracht doet. -/
  | bijUitbesteding
  deriving DecidableEq, Repr

/-- Art. 6.3 lid 1–6 en 8 en 6.4: mag de stap? `belangRijk`: het Rijk heeft er nog belang bij (lid 8). -/
@[artikel "6.3" 1, artikel "6.3" 2, artikel "6.3" 3, artikel "6.3" 4, artikel "6.3" 5, artikel "6.3" 6, artikel "6.3" 8, artikel "6.4"]
def Toezichtstap.mag (belangRijk : Bool) : Toezichtstap → Bool
  | .nadereInlichtingen aanleiding => belangRijk && aanleiding
  | .volledigOnderzoek nodig onderAccountant => belangRijk && nodig && onderAccountant
  | .stukkenOpvragen | .administratieonderzoek | .accountantsdossier => belangRijk
  /- Lid 8 noemt art. 6.4 niet, maar dat artikel verwijst naar het onderzoek van lid 3. -/
  | .bijUitbesteding => belangRijk

/-- **Doorvragen kan pas als de stukken daar aanleiding toe geven; een administratieonderzoek kan meteen.** Wie de boekhouding uitbesteedt, houdt haar daarmee niet buiten bereik. Een onderzoek in alle hoeken vraagt een accountant. -/
theorem toezichtstap_volgorde (s : Toezichtstap) (n : Bool) : (Toezichtstap.nadereInlichtingen false).mag true = false ∧ (Toezichtstap.nadereInlichtingen true).mag true = true ∧ Toezichtstap.administratieonderzoek.mag true = true ∧ Toezichtstap.bijUitbesteding.mag true = true ∧ (Toezichtstap.volledigOnderzoek n false).mag true = false ∧
    (Toezichtstap.volledigOnderzoek n true).mag true = n ∧ Toezichtstap.stukkenOpvragen.mag true = true ∧ Toezichtstap.accountantsdossier.mag true = true ∧ s.mag false = false := by
  cases n <;> cases s <;> simp [Toezichtstap.mag]

/-- Art. 6.3 lid 7 en 7.34 lid 6: de bepalingen van de Awb over toezicht die overeenkomstig gelden: artikel en lid. Zonder lid: het hele artikel. -/
@[artikel "6.3" 7, artikel "7.34" 6]
def awbBijToezicht : List (String × Option Nat) := [("5:12", none), ("5:13", none), ("5:15", none), ("5:17", some 2), ("5:17", some 3)]

/-- Art. 6.3 lid 7 en 7.34 lid 6: mag de toezichthouder hier naar binnen? Net als elke toezichthouder van de Awb (art. 5:13 en 5:15). -/
@[artikel "6.3" 7, artikel "7.34" 6]
def magBinnen (redelijkerwijsNodig woning toestemmingBewoner : Bool) : Bool := Awb.art5_15_magBetreden (Awb.art5_13_14_magUitoefenen true redelijkerwijsNodig [] .plaatsBetreden) woning toestemmingBewoner

/-- **Een subsidiecontroleur komt een woning niet in zonder toestemming, ook niet als daar het bedrijf zit.** De algemene plicht om mee te werken (art. 5:20 Awb) is niet van toepassing verklaard; de plicht om informatie te geven staat in de wet zelf. -/
theorem binnentreden_woning (n t w : Bool) : magBinnen true true false = false ∧ magBinnen true true true = true ∧ magBinnen true false t = true ∧ magBinnen false w t = false ∧ awbBijToezicht = [("5:12", none), ("5:13", none), ("5:15", none), ("5:17", some 2), ("5:17", some 3)] ∧ awbBijToezicht.lookup "5:20" = none ∧ magBinnen n true t = (n && t) := by
  cases n <;> cases t <;> cases w <;> decide

/-! ## De uitzondering voor andere overheden (art. 6.3 lid 9) -/

/-- Art. 6.3 lid 9: moet de minister bij deze organisatie een onderzoek achterwege laten? Alleen voor een bijdrage uit de rijksbegroting (art. 6.1 onder a). -/
@[artikel "6.3" 9]
def geenOnderzoek (o : Organisatiesoort) (steun : Overheidssteun) : Bool :=
  o.andereOverheid && match steun with
    | .rijk | .fiscaal _ => true
    | .europees _ => false

/-- **Bij een gemeente met rijkssubsidie doet de minister geen onderzoek, bij een gemeente met Europese subsidie wel.** Doet het Rijk mee in een gemeenschappelijke regeling, dan is die ook niet beschermd. -/
theorem geenOnderzoek_gemeente (o : Organisatiesoort) (b : Bool) : geenOnderzoek .gemeente .rijk = true ∧ geenOnderzoek o (.europees b) = false ∧ geenOnderzoek (.gemeenschappelijkeRegeling true) .rijk = false ∧ (geenOnderzoek o .rijk = true ↔ o.andereOverheid = true) ∧ geenOnderzoek .rechtspersoon (.fiscaal b) = false := by
  refine ⟨rfl, by simp [geenOnderzoek], rfl, by simp [geenOnderzoek], rfl⟩

/-- Art. 6.3 lid 9: het lid waarvan het zegt af te wijken. -/
@[artikel "6.3" 9]
def art6_3_lid9_afwijkingVan : Nat := 2

/-- Het lid van art. 6.3 (of 0 voor art. 6.4) waarin de stap staat, en of de tekst haar een "onderzoek" noemt of laat "onderzoeken". -/
@[artikel "6.3" 1, artikel "6.3" 2, artikel "6.3" 3, artikel "6.3" 4, artikel "6.3" 5, artikel "6.4"]
def Toezichtstap.lidEnOnderzoek : Toezichtstap → Nat × Bool
  | .stukkenOpvragen => (1, false)
  | .nadereInlichtingen _ => (2, false)
  | .administratieonderzoek => (3, true)
  | .volledigOnderzoek _ _ => (4, true)
  | .accountantsdossier => (5, false)
  | .bijUitbesteding => (0, true)

/-- De plaats van elke stap in de wet. -/
theorem lidEnOnderzoek_tabel (a n b : Bool) : [Toezichtstap.stukkenOpvragen, .nadereInlichtingen a, .administratieonderzoek, .volledigOnderzoek n b, .accountantsdossier, .bijUitbesteding].map (·.lidEnOnderzoek) = [(1, false), (2, false), (3, true), (4, true), (5, false), (0, true)] := rfl

/-- **De bescherming van gemeenten noemt het verkeerde lid.** Lid 9 verbiedt "in afwijking van het tweede lid" een onderzoek, maar lid 2 gaat over inlichtingen; onderzoeken staan in lid 3 en 4. -/
@[verkeerdeVerwijzing in "6.3" lid 9, staat "6.3" lid 2, bedoeld "6.3" lid 3 en "6.3" lid 4]
theorem art6_3_lid9_verkeerdLid (s : Toezichtstap) (h : s.lidEnOnderzoek.2 = true) : s.lidEnOnderzoek.1 ≠ art6_3_lid9_afwijkingVan := by cases s <;> simp_all [Toezichtstap.lidEnOnderzoek, art6_3_lid9_afwijkingVan]

/-! ## De accountant (art. 6.3 lid 5 en 6.5) en de EU-verklaring (art. 6.9) -/

/-- Art. 6.3 lid 5: mag de accountant inzage weigeren met een beroep op zijn geheimhoudingsplicht? -/
@[artikel "6.3" 5]
def accountantMagWeigeren (_geheimhoudingsplicht : Bool) : Bool := false

/-- Art. 6.5: is de accountant aansprakelijk voor schade doordat hij inzage gaf? Alleen als aannemelijk is dat hij het in redelijkheid niet had mogen doen. -/
@[artikel "6.5"]
def accountantAansprakelijk (schade inRedelijkheidNietGemogen : Bool) : Bool := schade && inRedelijkheidNietGemogen

/-- **De accountant moet praten, en wordt daarvoor beschermd.** -/
theorem accountant_beschermd (g s : Bool) : accountantMagWeigeren g = false ∧ accountantAansprakelijk s false = false ∧ accountantAansprakelijk true true = true ∧ accountantAansprakelijk false true = false := by cases g <;> cases s <;> decide

/-- De verklaring over EU-geld in gedeeld beheer (art. 6.9 en 7.31). -/
@[artikel "6.9" 1, artikel "6.9" 2, artikel "6.9" 3, artikel "6.9" 4, artikel "7.31"]
structure EUverklaring where
  /-- Lid 1: met de andere betrokken ministers. "kan": Nederland hoeft haar niet op te stellen. -/
  inOvereenstemming : Bool
  /-- Lid 3 en art. 7.31: de Rekenkamer heeft haar onderzocht. -/
  onderzochtDoorRekenkamer : Bool
  deriving DecidableEq, Repr

/-- Art. 6.9 lid 2: naar de Europese Commissie; daarvoor hoeft het onderzoek niet af te zijn. -/
@[artikel "6.9" 1, artikel "6.9" 2]
def EUverklaring.magNaarCommissie (v : EUverklaring) : Bool := v.inOvereenstemming

/-- Art. 6.9 lid 3 en 4: naar de Tweede Kamer pas "na het onderzoek". -/
@[artikel "6.9" 3, artikel "6.9" 4, artikel "7.31"]
def EUverklaring.magNaarKamer (v : EUverklaring) : Bool := v.inOvereenstemming && v.onderzochtDoorRekenkamer

/-- **Brussel kan de verklaring eerder krijgen dan de Tweede Kamer.** -/
theorem euverklaring_volgorde (o r : Bool) : (EUverklaring.mk true false).magNaarCommissie = true ∧ (EUverklaring.mk true false).magNaarKamer = false ∧ ((EUverklaring.mk o r).magNaarKamer = true → (EUverklaring.mk o r).magNaarCommissie = true) ∧ (EUverklaring.mk false r).magNaarCommissie = false ∧ (EUverklaring.mk true true).magNaarKamer = true := by cases o <;> cases r <;> decide

end Wetgeving.Comptabiliteitswet2016
