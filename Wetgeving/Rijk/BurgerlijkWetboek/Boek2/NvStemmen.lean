import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVergadering

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 4: stemmen, besluiten en statuten wijzigen (art. 2:117–2:128)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Naar de vergadering (art. 2:117–2:117c en 2:119) -/

/-- Wie voor een aandeelhouder of certificaathouder optreedt. -/
@[artikel "2:117" 1]
inductive Gemachtigde where
  /-- Advocaat, (toegevoegd of kandidaat-)notaris, registeraccountant of accountant-administratieconsulent. -/
  | beroepsbeoefenaar
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:117 lid 1, 2, 6 en 7: hij mag met zijn volmacht namens de houder komen. De volmacht is schriftelijk of elektronisch vastgelegd; de statuten kunnen vertegenwoordiging beperken, maar niet door de beroepsbeoefenaars en niet bij een
beursvennootschap. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 6, artikel "2:117" 7]
def Gemachtigde.toegelaten (g : Gemachtigde) (schriftelijkOfElektronisch statutenSluitenUit : Bool) (n : Notering) : Bool := schriftelijkOfElektronisch && (!statutenSluitenUit || g == .beroepsbeoefenaar || n.beurs)

/-- Wie iets in de vergadering wil doen. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 4, artikel "2:117" 5]
inductive Aanwezige where
  | aandeelhouder
  /-- Houder van een certificaat dat met medewerking van de nv is uitgegeven. -/
  | certificaathouder
  | bestuurderOfCommissaris
  /-- De accountant van art. 2:393; `overJaarrekening`: de vergadering besluit over de vaststelling van de jaarrekening. -/
  | accountant (overJaarrekening : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

/-- Wat iemand in de vergadering mag. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 4, artikel "2:117" 5]
structure Zaalrecht where
  bijwonen : Bool
  spreken : Bool
  stemmen : Bool
  /-- "als zodanig … een raadgevende stem". -/
  adviseren : Bool
  deriving DecidableEq, Repr

/-- Art. 2:117 lid 1–5: de rechten in de vergadering. `inGebreke`: de statuten sluiten wie in gebreke is een verplichting na te komen van deelname uit, en dat is hij. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 3, artikel "2:117" 4, artikel "2:117" 5]
def Aanwezige.recht (a : Aanwezige) (inGebreke : Bool) : Zaalrecht := match a with
  | .aandeelhouder => if inGebreke then ⟨false, false, false, false⟩ else ⟨true, true, true, false⟩
  | .certificaathouder => if inGebreke then ⟨false, false, false, false⟩ else ⟨true, true, false, false⟩
  | .bestuurderOfCommissaris => ⟨true, true, false, true⟩
  | .accountant over => ⟨over, over, false, false⟩
  | .buitenstaander => ⟨false, false, false, false⟩

/-- **Een certificaathouder mag alles zeggen maar niet stemmen, en je advocaat mag er altijd bij.** De accountant komt alleen voor de jaarrekening. -/
theorem art2_117_zaal : (Aanwezige.certificaathouder.recht false) = ⟨true, true, false, false⟩ ∧ (Aanwezige.aandeelhouder.recht false) = ⟨true, true, true, false⟩ ∧ (Aanwezige.aandeelhouder.recht true).bijwonen = false ∧
    (Aanwezige.certificaathouder.recht true).spreken = false ∧ (Aanwezige.bestuurderOfCommissaris.recht true) = ⟨true, true, false, true⟩ ∧ ((Aanwezige.accountant false).recht false).bijwonen = false ∧ ((Aanwezige.accountant true).recht false).spreken = true ∧
    ((Aanwezige.accountant true).recht false).stemmen = false ∧ (Aanwezige.buitenstaander.recht false).bijwonen = false ∧
    Gemachtigde.beroepsbeoefenaar.toegelaten true true .geen = true ∧ Gemachtigde.ander.toegelaten true true .geen = false ∧ Gemachtigde.ander.toegelaten true true .gereglementeerdeMarkt = true ∧ Gemachtigde.ander.toegelaten true false .geen = true ∧
    Gemachtigde.beroepsbeoefenaar.toegelaten false false .geen = false := by decide

/-- Art. 2:117 lid 3: de dag waarop bewijsstukken uiterlijk in bewaring moeten zijn, mag zo worden gesteld: niet vroeger dan de zevende dag voor de vergadering, en nooit bij een beursvennootschap. -/
@[artikel "2:117" 3]
def art2_117_lid3_inbewaring (inStatutenEnOproeping : Bool) (uiterlijk vergadering : Dag) (n : Notering) : Bool := inStatutenEnOproeping && !n.beurs && decide (vergadering ≤ uiterlijk + 7)

/-- Art. 2:117 lid 6 en 2:117a lid 5: een beursvennootschap moet de volmacht ook elektronisch kunnen ontvangen. -/
@[artikel "2:117" 6, artikel "2:117a" 5]
def volmachtElektronischTeMelden (n : Notering) : Bool := n.beurs

/-- Een voorwaarde aan het gebruik van het elektronische communicatiemiddel. -/
@[artikel "2:117a" 3]
structure Toegangsvoorwaarde where
  /-- Redelijk en nodig voor identificatie, betrouwbaarheid en veiligheid. -/
  redelijkEnNoodzakelijk : Bool
  /-- In de statuten zelf; anders krachtens de statuten. -/
  inStatutenZelf : Bool := true
  inOproeping : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:117a lid 3: de voorwaarde geldt. Staat zij niet in de statuten zelf, of gaat het om een beursvennootschap, dan moet de oproeping haar noemen. -/
@[artikel "2:117a" 3]
def Toegangsvoorwaarde.geldt (t : Toegangsvoorwaarde) (n : Notering) : Bool := t.redelijkEnNoodzakelijk && ((t.inStatutenZelf && !n.beurs) || t.inOproeping)

/-- Art. 2:117a lid 1, 2 en 4: elektronische deelname voldoet: in de statuten, met identificatie, rechtstreeks volgen en stemmen, en meepraten als de statuten dat vragen. Voor certificaathouders geldt hetzelfde. Dezelfde eisen gelden bij de vereniging
(art. 2:38 lid 6 en 7). -/
@[artikel "2:117a" 1, artikel "2:117a" 2, artikel "2:117a" 4]
def art2_117a_deelname (inStatuten identificeerbaar volgen stemmen meepratenVereist meepraten : Bool) : Bool := (art2_38_elektronisch inStatuten identificeerbaar volgen stemmen meepratenVereist meepraten true false 0).1

/-- **Zonder regel in de statuten is er geen digitale vergadering, en een livestream zonder stemknop is er ook geen.** Een onverwachte technische eis moet in de oproeping staan. -/
theorem art2_117a_livestream : art2_117a_deelname false true true true false true = false ∧ art2_117a_deelname true true true false false true = false ∧ art2_117a_deelname true true true true false false = true ∧ art2_117a_deelname true true true true true false = false ∧
    art2_117a_deelname true false true true false true = false ∧ art2_117a_deelname true true false true false true = false ∧ Toegangsvoorwaarde.geldt ⟨true, false, false⟩ .geen = false ∧ Toegangsvoorwaarde.geldt ⟨true, false, true⟩ .geen = true ∧
    Toegangsvoorwaarde.geldt ⟨true, true, false⟩ .geen = true ∧ Toegangsvoorwaarde.geldt ⟨true, true, false⟩ .gereglementeerdeMarkt = false ∧ Toegangsvoorwaarde.geldt ⟨false, true, true⟩ .geen = false ∧
    volmachtElektronischTeMelden .gereglementeerdeMarkt = true ∧ volmachtElektronischTeMelden .multilateraleHandelsfaciliteit = false ∧ art2_117_lid3_inbewaring true 93 100 .geen = true ∧ art2_117_lid3_inbewaring true 92 100 .geen = false ∧
    art2_117_lid3_inbewaring true 93 100 .gereglementeerdeMarkt = false ∧ art2_117_lid3_inbewaring false 93 100 .geen = false := by decide

/-- Art. 2:117b lid 3 en 5 en 2:119 lid 2 en 4: de dag van registratie: de achtentwintigste dag voor de vergadering, of bij een noodemissie van een bank (art. 2:115 lid 3) de dag uit de statuten. -/
@[artikel "2:117b" 3, artikel "2:117b" 5, artikel "2:119" 2, artikel "2:119" 4]
def registratiedag (vergadering : Dag) (noodemissieDag : Option Dag) : Dag := noodemissieDag.getD (vergadering - 28)

/-- Een aandeelhouder rond de registratiedag. -/
@[artikel "2:117b" 2, artikel "2:119" 1]
structure Aandelenperiode where
  gekregen : Dag
  verkocht : Option Dag := none
  /-- Ingeschreven in het register dat het bestuur aanwees. -/
  ingeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Hij had op deze dag de aandelen. -/
def Aandelenperiode.hadOp (a : Aandelenperiode) (d : Dag) : Bool := decide (a.gekregen ≤ d) && a.verkocht.all (d < ·)

/-- Waarom met een registratiedag wordt gewerkt (art. 2:119 lid 1). -/
@[artikel "2:119" 1]
inductive Registratiegrond where
  /-- Een machtiging van de algemene vergadering aan het bestuur, voor zoveel jaren. -/
  | machtiging (jaren : Nat)
  | statuten
  /-- Bij een beursvennootschap altijd. -/
  | beurs
  deriving DecidableEq, Repr

/-- Art. 2:119 lid 1: de grond is toereikend: een machtiging duurt hooguit vijf jaar, in de statuten kan het voor onbepaalde tijd. -/
@[artikel "2:119" 1]
def Registratiegrond.toereikend : Registratiegrond → Bool
  | .machtiging j => decide (j ≤ 5)
  | _ => true

/-- Art. 2:117b lid 2 en 2:119 lid 1: hij mag stemmen: met een registratiedag telt wie de aandelen toen had en was ingeschreven, zonder registratiedag wie ze bij de vergadering heeft. -/
@[artikel "2:117b" 2, artikel "2:119" 1]
def Aandelenperiode.magStemmen (a : Aandelenperiode) (vergadering : Dag) (g : Option Registratiegrond) : Bool :=
  if g.any (·.toereikend) then a.hadOp (registratiedag vergadering none) && a.ingeschreven else a.hadOp vergadering

/-- **Wie zijn aandelen een week voor de vergadering verkocht, stemt nog mee, en de koper niet.** Dat is de prijs van een vaste peildag. -/
theorem art2_119_verkoper : let v := Datum.nr ⟨2026, 9, 30⟩
    let verkoper : Aandelenperiode := { gekregen := 0, verkocht := some (v - 7) }; let koper : Aandelenperiode := { gekregen := v - 7 }
    verkoper.magStemmen v (some .beurs) = true ∧ koper.magStemmen v (some .beurs) = false ∧ verkoper.magStemmen v none = false ∧ koper.magStemmen v none = true ∧ ({ verkoper with ingeschreven := false } : Aandelenperiode).magStemmen v (some .beurs) = false ∧
    verkoper.magStemmen v (some (.machtiging 6)) = false ∧ verkoper.magStemmen v (some (.machtiging 5)) = true ∧ verkoper.magStemmen v (some .statuten) = true ∧ ({ gekregen := v - 28 } : Aandelenperiode).magStemmen v (some .beurs) = true ∧
    ({ gekregen := v - 27 } : Aandelenperiode).magStemmen v (some .beurs) = false ∧ ({ gekregen := 0, verkocht := some (v - 28) } : Aandelenperiode).magStemmen v (some .beurs) = false ∧ registratiedag v (some (v - 4)) = v - 4 := by decide +kernel

/-- Art. 2:117b lid 1 en 5: een stem vooraf, per brief of elektronisch, telt mee: de statuten staan het toe en zij is niet vóór de dag van registratie uitgebracht. -/
@[artikel "2:117b" 1, artikel "2:117b" 5]
def art2_117b_telt (inStatuten : Bool) (uitgebracht vergadering : Dag) (noodemissieDag : Option Dag) : Bool := inStatuten && decide (registratiedag vergadering noodemissieDag ≤ uitgebracht ∧ uitgebracht ≤ vergadering)

/-- Art. 2:117b lid 4 en 2:119 lid 3: de oproeping noemt de registratiedag, hoe men zich laat registreren en hoe men zijn rechten uitoefent. -/
@[artikel "2:117b" 4, artikel "2:119" 3]
def registratieInOproeping (dag wijzeRegistreren wijzeUitoefenen : Bool) : Bool := dag && wijzeRegistreren && wijzeUitoefenen

/-- Art. 2:117c en 2:120 lid 6: wat een stemmer terug hoort: een ontvangstbevestiging van een elektronische stem, en bij een beursvennootschap na afloop op verzoek (binnen drie maanden) een bevestiging dat zijn stem is geteld, als hij dat nog niet weet. -/
@[artikel "2:117c", artikel "2:120" 6]
def stembevestiging (elektronischGestemd : Bool) (n : Notering) (vergadering : Dag) (verzoek : Option Dag) (alBekend : Bool) : Bool × Bool :=
  (elektronischGestemd, n.beurs && !alBekend && binnenTermijn vergadering (.maanden 3) verzoek)

/-- **Te vroeg stemmen is niet stemmen**: een brief van een maand voor de vergadering telt niet, een van vier weken wel. Een vereniging is iets ruimer: dertig dagen (art. 2:38 lid 8). -/
theorem art2_117b_brief : let v := Datum.nr ⟨2026, 9, 30⟩
    art2_117b_telt true (v - 28) v none = true ∧ art2_117b_telt true (v - 29) v none = false ∧ (art2_38_elektronisch true true true true false false true true 29).2 = true ∧ art2_117b_telt false (v - 5) v none = false ∧ art2_117b_telt true (v + 1) v none = false ∧ art2_117b_telt true v v none = true ∧
    art2_117b_telt true (v - 5) v (some (v - 4)) = false ∧ registratieInOproeping true true false = false ∧ registratieInOproeping true false true = false ∧ registratieInOproeping false true true = false ∧ registratieInOproeping true true true = true ∧
    stembevestiging true .gereglementeerdeMarkt v (some (Datum.nr ⟨2026, 12, 30⟩)) false = (true, true) ∧ stembevestiging false .gereglementeerdeMarkt v (some (Datum.nr ⟨2026, 12, 31⟩)) false = (false, false) ∧
    (stembevestiging true .gereglementeerdeMarkt v (some v) true).2 = false ∧ (stembevestiging true .geen v (some v) false).2 = false := by decide +kernel

/-! ## Hoeveel stemmen (art. 2:118) -/

/-- Een aandeelhouder met zijn aandelen, als lijst van nominale bedragen. -/
@[artikel "2:118" 2, artikel "2:118" 3, artikel "2:118" 7]
structure Stemmer where
  aandelen : List Nat
  /-- Hij is de vennootschap of een dochter, of zij hebben de certificaten van deze aandelen, of vruchtgebruik of pand daarop. -/
  vennootschapOfDochter : Bool := false
  /-- Hij is in gebreke met een wettelijke of statutaire verplichting en de statuten ontzeggen hem daarom de stem. -/
  inGebreke : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:118 lid 1–3 en 7: het aantal stemmen: zo vaak als het kleinste aandeel in zijn gezamenlijke bedrag past, naar beneden afgerond. Bij gelijke aandelen is dat het aantal aandelen. -/
@[artikel "2:118" 1, artikel "2:118" 2, artikel "2:118" 3, artikel "2:118" 7]
def Stemmer.stemmen (s : Stemmer) (kleinsteAandeel : Nat) : Nat := if s.vennootschapOfDochter || s.inGebreke then 0 else s.aandelen.sum / kleinsteAandeel

/-- Een andere stemregeling in de statuten (art. 2:118 lid 4 en 5). -/
@[artikel "2:118" 4, artikel "2:118" 5]
inductive Stemregeling where
  /-- Lid 4: een plafond. `stemmenBijBedrag`: het aantal stemmen bij oplopende bedragen, als paren van gewone stemmen en toegekende stemmen. -/
  | plafond (stemmenBijBedrag : List (Nat × Nat))
  /-- Lid 5: een andere verdeling; het hoogste aantal stemmen dat een aandeelhouder krijgt. -/
  | anders (hoogste : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:118 lid 1, 4 en 5: de regeling mag. Bij een plafond krijgen gelijke bedragen gelijke stemmen en een groter bedrag verhoudingsgewijs niet meer dan een kleiner, en altijd ten minste één. Bij een andere verdeling heeft niemand meer dan zes stemmen,
of drie als er minder dan honderd aandelen zijn. -/
@[artikel "2:118" 1, artikel "2:118" 4, artikel "2:118" 5]
def Stemregeling.toegestaan (r : Stemregeling) (aantalAandelen : Nat) : Bool := match r with
  | .plafond l => l.all (fun (gewoon, krijgt) => decide (1 ≤ krijgt ∧ krijgt ≤ gewoon)) && l.all fun (g1, k1) => l.all fun (g2, k2) => !decide (g1 ≤ g2) || decide (k2 * g1 ≤ k1 * g2)
  | .anders h => decide (1 ≤ h ∧ h ≤ if 100 ≤ aantalAandelen then 6 else 3)

/-- **Een aandeel van € 10 geeft tien keer zoveel stemmen als een van € 1**, en wat overschiet telt niet. Eigen aandelen van de nv stemmen niet. -/
theorem art2_118_tellen : Stemmer.stemmen { aandelen := [1000, 100] } 100 = 11 ∧ Stemmer.stemmen { aandelen := [250] } 100 = 2 ∧ Stemmer.stemmen { aandelen := [100, 100, 100] } 100 = 3 ∧
    Stemmer.stemmen { aandelen := [1000], vennootschapOfDochter := true } 100 = 0 ∧ Stemmer.stemmen { aandelen := [1000], inGebreke := true } 100 = 0 := by decide

/-- **Een grote aandeelhouder aftoppen mag, hem bevoordelen niet.** Een plafond van vijftig stemmen kan; extra stemmen boven een grens niet. Wil de nv iets heel anders, dan is zes stemmen het hoogste, of drie bij een kleine nv. -/
theorem art2_118_plafond : (Stemregeling.plafond [(10, 10), (50, 50), (100, 50)]).toegestaan 1000 = true ∧ (Stemregeling.plafond [(10, 5), (100, 100)]).toegestaan 1000 = false ∧ (Stemregeling.plafond [(10, 0)]).toegestaan 1000 = false ∧
    (Stemregeling.plafond [(10, 11)]).toegestaan 1000 = false ∧ (Stemregeling.plafond [(10, 10), (10, 9)]).toegestaan 1000 = false ∧ (Stemregeling.plafond [(1, 1), (10, 1)]).toegestaan 1000 = true ∧
    (Stemregeling.anders 6).toegestaan 100 = true ∧ (Stemregeling.anders 7).toegestaan 100 = false ∧ (Stemregeling.anders 4).toegestaan 99 = false ∧ (Stemregeling.anders 3).toegestaan 99 = true ∧ (Stemregeling.anders 0).toegestaan 99 = false ∧ (Stemregeling.anders 1).toegestaan 99 = true := by
  decide

/-- Art. 2:118 lid 7, tweede zin: een vruchtgebruiker of pandhouder stemt nog op een aandeel dat van de nv of een dochter is geworden: alleen als zijn recht ouder is dan dat bezit. -/
@[artikel "2:118" 7]
def art2_118_lid7_blijftStemmen (rechtGevestigd vennootschapSinds : Dag) : Bool := decide (rechtGevestigd < vennootschapSinds)

/-- **De bank die al pand had voordat de nv de aandelen terugkocht, houdt haar stem.** -/
theorem art2_118_lid7_bank (d : Dag) : art2_118_lid7_blijftStemmen d (d + 1) = true ∧ art2_118_lid7_blijftStemmen d d = false := by simp [art2_118_lid7_blijftStemmen]

/-! ## Certificaathouders die zelf willen stemmen (art. 2:118a) -/

/-- Waarom het administratiekantoor een volmacht beperkt, weigert of herroept. -/
@[artikel "2:118a" 2]
inductive Volmachtweigering where
  /-- a: een openbaar bod, of de gerechtvaardigde verwachting daarvan, zonder overeenstemming met de nv. -/
  | bodZonderOvereenstemming
  /-- b: houders die samenwerken verschaffen zoveel van het geplaatste kapitaal. -/
  | blokVan (kapitaal geplaatst : Nat)
  /-- c: naar zijn oordeel is het stemmen "wezenlijk in strijd" met het belang van de nv en haar onderneming. -/
  | wezenlijkInStrijd
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:118a lid 2 en 3: het kantoor mag weigeren: op een van de drie gronden, gemotiveerd meegedeeld, en alleen als niet de meerderheid van zijn bestuur uit (oud-)bestuurders, werknemers of vaste adviseurs van de nv bestaat. -/
@[artikel "2:118a" 2, artikel "2:118a" 3]
def Volmachtweigering.toegestaan (w : Volmachtweigering) (gemotiveerdMeegedeeld meerderheidGelieerd : Bool) : Bool :=
  gemotiveerdMeegedeeld && !meerderheidGelieerd && match w with
    | .bodZonderOvereenstemming | .wezenlijkInStrijd => true
    | .blokVan k g => decide (g ≤ 4 * k)
    | .anders => false

/-- Art. 2:118a lid 1: de certificaathouder krijgt op verzoek een volmacht om zelf naar eigen inzicht te stemmen, als de certificaten met medewerking zijn uitgegeven en in ruime zin zijn genoteerd. -/
@[artikel "2:118a" 1]
def art2_118a_volmacht (metMedewerking : Bool) (n : Notering) (geweigerd : Option Volmachtweigering) (gemotiveerd meerderheidGelieerd : Bool) : Bool := metMedewerking && n.ruim && !geweigerd.any (·.toegestaan gemotiveerd meerderheidGelieerd)

/-- Art. 2:118a lid 4: deze bestuurder van het kantoor mag over de weigering en over het stemgedrag meestemmen: niet als hij met de nv is verbonden. -/
@[artikel "2:118a" 4]
def art2_118a_lid4_stemtMee (gelieerdMetVennootschap : Bool) : Bool := !gelieerdMetVennootschap

/-- **In vredestijd stemt de belegger zelf; bij een vijandig bod mag het administratiekantoor de stem houden**, maar niet als het kantoor vol zit met vrienden van de directie. -/
theorem art2_118a_vredestijd : art2_118a_volmacht true .gereglementeerdeMarkt none false false = true ∧ art2_118a_volmacht true .gereglementeerdeMarkt (some .bodZonderOvereenstemming) true false = false ∧
    art2_118a_volmacht true .gereglementeerdeMarkt (some .bodZonderOvereenstemming) true true = true ∧ art2_118a_volmacht true .gereglementeerdeMarkt (some .bodZonderOvereenstemming) false false = true ∧ art2_118a_volmacht true .geen none false false = false ∧
    art2_118a_volmacht false .gereglementeerdeMarkt none false false = false ∧ (Volmachtweigering.blokVan 25 100).toegestaan true false = true ∧ (Volmachtweigering.blokVan 24 100).toegestaan true false = false ∧ Volmachtweigering.wezenlijkInStrijd.toegestaan true false = true ∧
    Volmachtweigering.anders.toegestaan true false = false ∧ art2_118a_lid4_stemtMee true = false ∧ art2_118a_lid4_stemtMee false = true := by decide

/-! ## Besluiten (art. 2:120 en 2:128) -/

/-- Waarover wordt gestemd. -/
@[artikel "2:120" 1]
inductive Stemonderwerp where
  | verkiezingVanPersonen | anderVoorstel
  deriving DecidableEq, Repr

/-- De uitslag. -/
@[artikel "2:120" 1]
inductive Uitslag where
  | aangenomen | verworpen | loting
  /-- De statuten wijzen bijvoorbeeld een derde aan. -/
  | volgensStatuten
  deriving DecidableEq, Repr

/-- Art. 2:120 lid 1: de uitslag bij gewone meerderheid. Staken de stemmen, dan beslist bij personen het lot en is een ander voorstel verworpen, tenzij de statuten iets anders regelen. -/
@[artikel "2:120" 1]
def Stemming.uitslag (s : Stemming) (o : Stemonderwerp) (statutenBijStaken : Bool) : Uitslag :=
  if s.volstrekt then .aangenomen
  else if s.uitgebracht = 2 * s.voor && decide (0 < s.uitgebracht) then (if statutenBijStaken then .volgensStatuten else if o == .verkiezingVanPersonen then .loting else .verworpen)
  else .verworpen

/-- Art. 2:120 lid 2 en 3: het vereiste quorum is gehaald. De wet vraagt er geen; vragen de statuten het en is het niet gehaald, dan kan een tweede vergadering besluiten zonder quorum, als de oproeping dat met de reden meldt en de statuten het niet uitsluiten. -/
@[artikel "2:120" 2, artikel "2:120" 3]
def art2_120_quorum (statutenQuorum : Option Nat) (vertegenwoordigd : Nat) (tweedeVergadering oproepingMeldtDat statutenSluitenUit : Bool) : Bool :=
  statutenQuorum.all fun q => decide (q ≤ vertegenwoordigd) || (tweedeVergadering && oproepingMeldtDat && !statutenSluitenUit)

/-- **Bij gelijke stemmen is een voorstel van de baan, maar een benoeming wordt geloot.** Vijf procent opkomst is genoeg, tenzij de statuten meer vragen, en dan nog lukt het meestal de tweede keer. -/
theorem art2_120_staken (k : Nat) : Stemming.uitslag { voor := k + 1, uitgebracht := 2 * (k + 1) } .verkiezingVanPersonen false = .loting ∧ Stemming.uitslag { voor := k + 1, uitgebracht := 2 * (k + 1) } .anderVoorstel false = .verworpen ∧
    Stemming.uitslag { voor := k + 1, uitgebracht := 2 * (k + 1) } .anderVoorstel true = .volgensStatuten ∧ Stemming.uitslag { voor := k + 1, uitgebracht := 2 * k + 1 } .anderVoorstel false = .aangenomen ∧
    Stemming.uitslag { voor := k, uitgebracht := 2 * k + 1 } .verkiezingVanPersonen true = .verworpen ∧ Stemming.uitslag { voor := 0, uitgebracht := 0 } .verkiezingVanPersonen false = .verworpen ∧
    art2_120_quorum none 5 false false false = true ∧ art2_120_quorum (some 50) 49 false false false = false ∧ art2_120_quorum (some 50) 50 false false false = true ∧ art2_120_quorum (some 50) 5 true true false = true ∧ art2_120_quorum (some 50) 5 true false false = false ∧
    art2_120_quorum (some 50) 5 true true true = false ∧ art2_120_quorum (some 50) 5 false true false = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;> simp [Stemming.uitslag, Stemming.volstrekt] <;> omega

/-- De gegevens per besluit bij een beursvennootschap. -/
@[artikel "2:120" 5]
structure Stemregistratie where
  /-- a: het aantal aandelen met geldige stemmen. -/ aandelen : Nat
  /-- c: het totale aantal geldige stemmen. -/ stemmen : Nat
  /-- d -/ voor : Nat
  /-- d -/ tegen : Nat
  /-- d -/ onthoudingen : Nat
  deriving DecidableEq, Repr

/-- Art. 2:120 lid 5 onder b en c: het percentage van het geplaatste kapitaal (in honderdsten van een procent), en of de cijfers kloppen: voor en tegen zijn samen alle geldige stemmen. -/
@[artikel "2:120" 5]
def Stemregistratie.verantwoording (r : Stemregistratie) (geplaatst : Nat) : Nat × Bool := (r.aandelen * 10000 / geplaatst, decide (r.voor + r.tegen = r.stemmen))

/-- Art. 2:120 lid 4: het bestuur houdt aantekening van de besluiten, die houders van aandelen en certificaten kunnen inzien; een afschrift kost hooguit de kostprijs. Uitkomst voor deze lezer: de hoogste prijs, of `none`. -/
@[artikel "2:120" 4]
def art2_120_lid4_afschrift (l : Stukkenlezer) (kostprijs : Nat) : Option Nat := if l == .houder then some kostprijs else none

/-- **Een onthouding is geen stem**, en de notulen zijn, anders dan de jaarstukken, niet gratis. -/
theorem art2_120_onthouding (n : Nat) : (Stemregistratie.mk 5000 5000 3000 2000 n).verantwoording 10000 = (5000, true) ∧ (Stemregistratie.mk 5000 5000 3000 1999 1).verantwoording 10000 = (5000, false) ∧
    art2_120_lid4_afschrift .houder 15 = some 15 ∧ Stukkenlezer.houder.inzage false false false 15 = some 0 ∧ art2_120_lid4_afschrift .ander 15 = none := by
  refine ⟨by simp [Stemregistratie.verantwoording], by decide, by decide, by decide, by decide⟩

/-- Art. 2:128: een besluit buiten vergadering is geldig: de statuten staan het toe, er zijn geen aandelen aan toonder of met medewerking uitgegeven certificaten, en alle stemgerechtigde aandeelhouders stemden voor, schriftelijk of (als de statuten het niet
uitsluiten) elektronisch. -/
@[artikel "2:128" 1, artikel "2:128" 2]
def art2_128_buitenVergadering (inStatuten toonderOfCertificaten allenVoor elektronisch statutenSluitenElektronischUit : Bool) : Bool := inStatuten && !toonderOfCertificaten && allenVoor && !(elektronisch && statutenSluitenElektronischUit)

/-- **In een familie-nv kan een rondje mail genoeg zijn, als niemand tegen is.** Met certificaathouders kan het niet: die moeten kunnen komen meepraten. -/
theorem art2_128_mail : art2_128_buitenVergadering true false true true false = true ∧ art2_128_buitenVergadering true false false true false = false ∧ art2_128_buitenVergadering true true true false false = false ∧ art2_128_buitenVergadering false false true false false = false ∧
    art2_128_buitenVergadering true false true true true = false ∧ art2_128_buitenVergadering true false true false true = true := by decide

/-! ## De statuten wijzigen (art. 2:121–2:127) -/

/-- Een wijziging van de statuten. -/
@[artikel "2:121" 1, artikel "2:121" 2, artikel "2:121" 3]
structure Statutenwijziging where
  /-- De statuten sluiten wijziging (van deze bepaling) uit, of dit is de bepaling die dat doet. -/
  uitgesloten : Bool := false
  /-- De statuten beperken wijziging, bijvoorbeeld met een grotere meerderheid; `some b`: aan die beperking is al dan niet voldaan. Zij geldt ook voor de beperkende bepaling zelf. -/
  beperking : Option Bool := none
  stemming : Stemming
  deriving DecidableEq, Repr

/-- Art. 2:121: het besluit is genomen. Wat is uitgesloten, kan toch met algemene stemmen in een voltallige vergadering. -/
@[artikel "2:121" 1, artikel "2:121" 2, artikel "2:121" 3]
def Statutenwijziging.aangenomen (w : Statutenwijziging) : Bool := if w.uitgesloten then w.stemming.eenstemmigVoltallig else w.beperking.getD true && w.stemming.volstrekt

/-- Art. 2:121a: de omzetting van guldens naar euro's: verhogen met een volstrekte meerderheid; verlagen met twee derde als minder dan de helft van het kapitaal er is; en elke soort (ook aandelen met een andere nominale waarde) die erop achteruitgaat, keurt
apart goed. -/
@[artikel "2:121a" 1, artikel "2:121a" 2]
def art2_121a_aangenomen (verhoging : Bool) (s : Stemming) (benadeeldeSoortenAkkoord : List Bool) : Bool := (if verhoging then s.volstrekt else s.zwaarderBijLageOpkomst) && benadeeldeSoortenAkkoord.all id

/-- **Niets is in steen gebeiteld als iedereen het eens is.** Een verbod om de statuten te wijzigen houdt een meerderheid tegen, maar niet alle aandeelhouders samen. Anders dan bij een vereniging (art. 2:43) is een gewone meerderheid genoeg. -/
theorem art2_121_steen : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }
    Statutenwijziging.aangenomen { stemming := s } = true ∧ art2_43_besluit 6 10 true false true none = false ∧ Statutenwijziging.aangenomen { stemming := s, beperking := some false } = false ∧ Statutenwijziging.aangenomen { stemming := s, beperking := some true } = true ∧
    Statutenwijziging.aangenomen { stemming := s, uitgesloten := true } = false ∧ Statutenwijziging.aangenomen { stemming := { s with voor := 10, vertegenwoordigd := 100 }, uitgesloten := true } = true ∧ Statutenwijziging.aangenomen { stemming := { s with voor := 5 } } = false ∧
    art2_121a_aangenomen true s [] = true ∧ art2_121a_aangenomen false s [] = false ∧ art2_121a_aangenomen true s [true, false] = false ∧ art2_121a_aangenomen false { s with vertegenwoordigd := 50 } [true] = true := by decide

/-- Art. 2:122: het recht dat de statuten aan een ander dan de aandeelhouders als zodanig geven, vervalt door de wijziging: alleen als hij instemt, of als de bevoegdheid tot wijziging bij de toekenning uitdrukkelijk was voorbehouden. -/
@[artikel "2:122"]
def art2_122_rechtVervalt (aandeelhouderAlsZodanig stemtIn voorbehouden : Bool) : Bool := aandeelhouderAlsZodanig || stemtIn || voorbehouden

/-- Art. 2:123: het voorstel is goed voorbereid: gemeld in de oproeping en woordelijk op kantoor ter inzage tot het einde van de vergadering, met gratis afschriften voor houders van aandelen en certificaten. Anders kan alleen een voltallige en eenstemmige
vergadering besluiten (art. 2:114 lid 2). -/
@[artikel "2:123" 1, artikel "2:123" 2, artikel "2:123" 3, artikel "2:123" 4]
def art2_123_voorbereid (gemeld woordelijkTerInzage gratisAfschrift ookCertificaathouders : Bool) (s : Stemming) : Bool := (gemeld && woordelijkTerInzage && gratisAfschrift && ookCertificaathouders) || s.eenstemmigVoltallig

/-- Een akte van statutenwijziging. -/
@[artikel "2:124" 1, artikel "2:124" 3, artikel "2:126", artikel "2:127"]
structure Wijzigingsakte where
  besluit : Statutenwijziging
  /-- Een notariële akte in het Nederlands; een notarieel proces-verbaal van de vergadering kan ook. -/
  notarieelInNederlands : Bool := true
  /-- Het maatschappelijk kapitaal verandert; `some b`: de akte noemt al dan niet het geplaatste deel. -/
  kapitaalGewijzigd : Option Bool := none
  /-- De nv is failliet; `some b`: de curator stemde al dan niet in. -/
  faillissement : Option Bool := none
  /-- Afschrift en gewijzigde statuten liggen bij het handelsregister. -/
  neergelegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:124 lid 1 en 2:127: de wijziging is van kracht. Zonder notariële akte is zij nietig; in faillissement is toestemming van de curator nodig. -/
@[artikel "2:124" 1, artikel "2:127"]
def Wijzigingsakte.werkt (w : Wijzigingsakte) : Bool := w.besluit.aangenomen && w.notarieelInNederlands && w.faillissement.getD true

/-- Art. 2:124 lid 3 en 2:126: het papierwerk is compleet. -/
@[artikel "2:124" 3, artikel "2:126"]
def Wijzigingsakte.compleet (w : Wijzigingsakte) : Bool := w.kapitaalGewijzigd.getD true && w.neergelegd

/-- Art. 2:124 lid 2: het bestuur mag de akte laten verlijden, ook zonder machtiging. -/
@[artikel "2:124" 2]
def art2_124_lid2_magVerlijden (o : Vennootschapsorgaan) (gemachtigd : Bool) : Bool := o == .bestuur || gemachtigd

/-- Art. 2:124 en 2:6 lid 1: op de wijziging kan de nv zich tegenover een onkundige wederpartij pas beroepen als zij is neergelegd. -/
theorem art2_126_onkundige (d : Dag) (w : Wijzigingsakte) (h : w.neergelegd = false) : w.compleet = false ∧ art2_6_tegenwerpelijk true false (if w.neergelegd then some d else none) d = false := by
  simp [Wijzigingsakte.compleet, h, art2_6_tegenwerpelijk]

/-- **Zonder notaris verandert er niets, en in faillissement niets zonder de curator.** Een beschermd recht van een vakbond in de statuten kan niet zomaar worden geschrapt. -/
theorem art2_124_notaris : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }; let w : Wijzigingsakte := { besluit := { stemming := s } }
    w.werkt = true ∧ ({ w with notarieelInNederlands := false } : Wijzigingsakte).werkt = false ∧ ({ w with faillissement := some false } : Wijzigingsakte).werkt = false ∧ ({ w with faillissement := some true } : Wijzigingsakte).werkt = true ∧
    ({ w with besluit := { stemming := { s with voor := 5 } } } : Wijzigingsakte).werkt = false ∧ ({ w with neergelegd := true, kapitaalGewijzigd := some false } : Wijzigingsakte).compleet = false ∧ ({ w with neergelegd := true } : Wijzigingsakte).compleet = true ∧
    ({ w with neergelegd := true, kapitaalGewijzigd := some true } : Wijzigingsakte).compleet = true ∧ art2_124_lid2_magVerlijden .bestuur false = true ∧ art2_124_lid2_magVerlijden .raadVanCommissarissen false = false ∧ art2_124_lid2_magVerlijden .raadVanCommissarissen true = true ∧
    art2_122_rechtVervalt false false false = false ∧ art2_122_rechtVervalt false false true = true ∧ art2_122_rechtVervalt false true false = true ∧ art2_122_rechtVervalt true false false = true ∧
    art2_123_voorbereid true true true true s = true ∧ art2_123_voorbereid false true true true s = false ∧ art2_123_voorbereid true false true true s = false ∧ art2_123_voorbereid true true false true s = false ∧ art2_123_voorbereid true true true false s = false ∧
    art2_123_voorbereid false false false false { s with voor := 10, vertegenwoordigd := 100 } = true := by decide

/-! ## Grenzen -/

/-- **Wie in gebreke is, mag niets, en alleen aandeelhouders stemmen.** De accountant komt om te antwoorden, niet om te adviseren. -/
theorem art2_117_niets : Aanwezige.aandeelhouder.recht true = ⟨false, false, false, false⟩ ∧ Aanwezige.certificaathouder.recht true = ⟨false, false, false, false⟩ ∧ (Aanwezige.accountant true).recht false = ⟨true, true, false, false⟩ ∧
    Aanwezige.buitenstaander.recht false = ⟨false, false, false, false⟩ := by decide

/-- **Eén te gulle stap maakt het hele plafond ongeldig**, en een voltallig bezochte vergadering is precies honderd procent. -/
theorem art2_118_stap : (Stemregeling.plafond [(10, 11), (20, 12)]).toegestaan 1000 = false ∧ ((Stemregistratie.mk 10000 10000 10000 0 0).verantwoording 10000).1 = 10000 := by decide

end Wetgeving.BurgerlijkWetboek
