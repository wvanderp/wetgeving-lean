import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Bewijs

/-!
# Burgerlijk Wetboek Boek 1, titel 4: ambtenaar, registers, bewijs en verbetering (art. 1:16–1:18d en 1:22–1:24b)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Art. 1:18 lid 4 (akten in elektronische vorm) is volgens de tekst zelf nog niet in werking getreden. Wel verwijst art. 1:18b lid 1 onder c
ernaar.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De ambtenaar (art. 1:16–1:16d) -/

/-- Bij wie een ambtenaar in dienst is (art. 1:16 lid 3). -/
@[artikel "1:16" 3]
inductive Standwerkgever where
  /-- Deze of een andere gemeente. -/
  | gemeente
  /-- Een samenwerkingsverband van art. 8 van de Wet gemeenschappelijke regelingen. -/
  | samenwerkingsverband (v : WetGemeenschappelijkeRegelingen.Vorm)
  /-- Een andere werkgever, zoals een bedrijf of het Rijk. -/
  | anders
  deriving DecidableEq, Repr

/-- Lid 3: bij deze werkgever kan een gewone ambtenaar van de burgerlijke stand in dienst zijn: een gemeente, een openbaar lichaam of een bedrijfsvoeringsorganisatie. Die laatste twee zijn de vormen
die rechtspersoon zijn. -/
@[artikel "1:16" 3]
def Standwerkgever.toegestaan : Standwerkgever → Bool
  | .gemeente => true
  | .samenwerkingsverband v => v.rechtspersoon
  | .anders => false

/-- Een kandidaat of benoemde ambtenaar van de burgerlijke stand. -/
@[artikel "1:16" 1, artikel "1:16" 2, artikel "1:16" 3, artikel "1:16" 4]
structure StandAmbtenaar where
  buitengewoon : Bool := false
  /-- Lid 3. -/
  werkgever : Standwerkgever := .gemeente
  /-- Lid 2: maakt in zijn ambt een onderscheid als bedoeld in art. 1 van de Algemene wet gelijke behandeling, zonder wettelijk voorschrift.
  Daaronder valt wie geen paren van gelijk geslacht wil trouwen. -/
  maaktOnderscheid : Bool := false
  aangewezenDoorBW : Bool := true
  beedigd : Bool := true
  deriving DecidableEq, Repr

/-- Lid 2 en 3: aanwijsbaar. -/
@[artikel "1:16" 2, artikel "1:16" 3]
def StandAmbtenaar.aanwijsbaar (a : StandAmbtenaar) : Bool := !a.maaktOnderscheid && (a.buitengewoon || a.werkgever.toegestaan)

/-- Lid 2 en 4: hij mag het ambt uitoefenen na aanwijzing en eed. De Friese tekst van lid 5 geldt evengoed. -/
@[artikel "1:16" 2, artikel "1:16" 4, artikel "1:16" 5]
def StandAmbtenaar.magWerken (a : StandAmbtenaar) : Bool := a.aanwijsbaar && a.aangewezenDoorBW && a.beedigd

/-- Lid 1: elke gemeente heeft er minstens twee. Buitengewone ambtenaren tellen daarvoor niet, en wie onderscheid maakt ook niet. -/
@[artikel "1:16" 1]
def art1_16_genoeg (as : List StandAmbtenaar) : Bool := decide (2 ≤ (as.filter fun a => !a.buitengewoon && !a.maaktOnderscheid).length)

/-- **Een weigerambtenaar kan niet worden aangewezen**, ook niet als buitengewoon ambtenaar. -/
theorem art1_16_weigerambtenaar (a : StandAmbtenaar) (h : a.maaktOnderscheid = true) : a.magWerken = false := by
  simp [StandAmbtenaar.magWerken, StandAmbtenaar.aanwijsbaar, h]

/-- **Gemeenten kunnen hun burgerlijke stand samen onderbrengen, maar niet uitbesteden.** Sinds 1 juli 2025 mag de ambtenaar in dienst zijn van een openbaar lichaam of bedrijfsvoeringsorganisatie; wie bij een bedrijf werkt, kan alleen buitengewoon ambtenaar zijn. -/
theorem art1_16_lid3_samenwerking (a : StandAmbtenaar) (h : a.maaktOnderscheid = false) :
    { a with werkgever := .samenwerkingsverband .openbaarLichaam }.aanwijsbaar = true ∧ { a with werkgever := .samenwerkingsverband .bedrijfsvoeringsorganisatie }.aanwijsbaar = true ∧
      { a with werkgever := .samenwerkingsverband .gemeenschappelijkOrgaan }.aanwijsbaar = a.buitengewoon ∧ { a with werkgever := .anders }.aanwijsbaar = a.buitengewoon := by
  simp [StandAmbtenaar.aanwijsbaar, Standwerkgever.toegestaan, WetGemeenschappelijkeRegelingen.Vorm.rechtspersoon, h]

/-- Art. 1:16a lid 1: de taak van de gewone ambtenaar. Lid 2: een buitengewoon ambtenaar doet alleen wat in deze artikelen staat, vooral
trouwen, registreren en omzetten. -/
@[artikel "1:16a" 1, artikel "1:16a" 2]
def art1_16a_magTaak (buitengewoon : Bool) (artikelnr : String) : Bool :=
  !buitengewoon || ["1:45", "1:45a", "1:58", "1:63", "1:64", "1:65", "1:67", "1:80a", "1:80g"].contains artikelnr

/-- Een buitengewoon ambtenaar trouwt, maar maakt geen geboorteakte op en sluit geen partnerschap met wederzijds goedvinden af. -/
theorem art1_16a_buitengewoon :
    art1_16a_magTaak true "1:63" = true ∧ art1_16a_magTaak true "1:19" = false ∧ art1_16a_magTaak true "1:80c" = false := by decide

/-- Art. 1:16b: de ambtenaar procedeert over Boek 1 zonder advocaat. -/
@[artikel "1:16b"]
def art1_16b_advocaatNodig (inUitoefeningAmbt opGrondVanBoek1 : Bool) : Bool := !(inUitoefeningAmbt && opGrondVanBoek1)

/-- Art. 1:16c: burgemeester en wethouders bepalen de openingsuren; voor zaterdag, zondag, erkende feestdagen en andere dagen waarop de
gemeente dicht is, geldt een aparte regeling. -/
@[artikel "1:16c"]
def art1_16c_aparteRegeling (dag : Dag) (erkendeFeestdag aangewezenDag : Bool) : Bool :=
  (Kalender.weekdag dag).isWeekend || erkendeFeestdag || aangewezenDag

/-- Onderwerpen die een AMvB regelt. -/
@[artikel "1:16d", artikel "1:17c", artikel "1:18" 5, artikel "1:18b" 2, artikel "1:18d" 1, artikel "1:18d" 2, artikel "1:19j" 1, artikel "1:19j" 2,
  artikel "1:20d", artikel "1:21" 3, artikel "1:23b" 4]
inductive StandAmvb where
  | voorzieningenEnTaak
  | inrichtingRegisters
  | opmakenAkten
  | elektronischSysteem
  | dubbelenEnBewaring
  | geboorteEnOverlijden
  /-- Art. 1:19j lid 2: akten bij een verkeersverbod of andere buitengewone omstandigheden, en van gesneuvelde militairen. -/
  | buitengewoneOmstandigheden
  | latereVermeldingen
  | inschrijvingUitspraken
  | afschriftenEnUittreksels
  deriving DecidableEq, Repr

/-! ## De registers (art. 1:17–1:17c) -/

@[artikel "1:17" 1, artikel "1:17" 2]
inductive Standregister where
  | geboorten
  | huwelijken
  | partnerschappen
  | overlijden
  /-- Alleen in Den Haag: uitspraken over huwelijken waarvan de akte niet in Nederland staat (art. 1:21). -/
  | rechterlijkeUitspraken
  deriving DecidableEq, Repr

/-- Art. 1:17: heeft deze gemeente dit register? -/
@[artikel "1:17" 1, artikel "1:17" 2]
def Standregister.bestaatIn (gemeente : String) : Standregister → Bool
  | .rechterlijkeUitspraken => gemeente == "'s-Gravenhage"
  | _ => true

/-- Art. 1:17a lid 2: na hoeveel jaar een afgesloten register naar het archief gaat. Voor het Haagse register van uitspraken noemt de wet
geen termijn. -/
@[artikel "1:17a" 2]
def Standregister.jarenInGemeentehuis : Standregister → Option Nat
  | .geboorten => some 100
  | .huwelijken | .partnerschappen => some 75
  | .overlijden => some 50
  | .rechterlijkeUitspraken => none

/-- Waar het register op een dag mag zijn: tot de termijn om is in het gemeentehuis (art. 1:17a lid 1). `overgebracht`: feitelijk
overgebracht naar de archiefbewaarplaats, waarvan de beheerder dan bewaart en afschriften geeft (art. 1:17b). -/
@[artikel "1:17a" 1, artikel "1:17a" 2, artikel "1:17b"]
def Standregister.overbrengenMag (r : Standregister) (afgesloten op : Dag) : Bool :=
  r.jarenInGemeentehuis.any fun n => decide (Kalender.jarenLater afgesloten n ≤ op)

/-- **Een overlijdensakte is eerder archief dan een geboorteakte**: wie in 1970 stierf is al overgebracht, wie toen werd geboren nog niet. -/
theorem art1_17a_volgorde :
    Standregister.overlijden.overbrengenMag (Datum.nr ⟨1970, 12, 31⟩) (Datum.nr ⟨2024, 2, 9⟩) = true ∧
      Standregister.geboorten.overbrengenMag (Datum.nr ⟨1970, 12, 31⟩) (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

vereist Archiefwet1995 voor Standregister.overbrengenMag omdat "art. 1:17a lid 1: de gemeentelijke archiefbewaarplaats"
vereist AlgemeneWetGelijkeBehandeling art "1" voor StandAmbtenaar.aanwijsbaar omdat "art. 1:16 lid 2: het onderscheid"

/-! ## Akten en partijen (art. 1:18–1:18d) -/

/-- Art. 1:18 lid 1: in de akte staat alleen wat bij of krachtens de wet moet worden verklaard of opgenomen. -/
@[artikel "1:18" 1]
def art1_18_lid1_inhoud (voorgeschreven opgenomen : List String) : Bool := opgenomen.all voorgeschreven.contains

/-- Art. 1:18a lid 1, 2 en 4: wie een aangifte doet of een verklaring aflegt is partij; belanghebbende partij is wie daarmee rechtsgevolg
teweegbrengt voor zichzelf of een medepartij. Bij een volmacht zijn gevolmachtigde en vertegenwoordigde allebei partij. -/
@[artikel "1:18a" 1, artikel "1:18a" 2, artikel "1:18a" 4]
structure Aktepartij where
  doetAangifteOfVerklaart : Bool
  brengtRechtsgevolgTeweeg : Bool
  /-- Laat zich vertegenwoordigen, met een authentieke volmacht of niet. -/
  gevolmachtigdeMetAuthentiekeAkte : Option Bool := none
  isDeAmbtenaarZelf : Bool := false
  deriving DecidableEq, Repr

@[artikel "1:18a" 1, artikel "1:18a" 2]
def Aktepartij.belanghebbend (p : Aktepartij) : Bool := p.doetAangifteOfVerklaart && p.brengtRechtsgevolgTeweeg

/-- Art. 1:18a lid 3: alleen een belanghebbende partij mag iemand sturen, en alleen met een authentieke volmacht. -/
@[artikel "1:18a" 3]
def Aktepartij.volmachtInOrde (p : Aktepartij) : Bool := p.gevolmachtigdeMetAuthentiekeAkte.all (· && p.belanghebbend)

/-- Waarom een akte niet wordt opgemaakt. -/
@[artikel "1:18c" 1, artikel "1:18c" 2, artikel "1:18a" 5]
inductive Akteweigering where
  /-- Art. 1:18c lid 1: gevraagde stukken ontbreken of zijn onvoldoende. -/
  | bescheiden
  /-- Art. 1:18c lid 2. -/
  | openbareOrde
  /-- Art. 1:18a lid 5: de ambtenaar is zelf partij. -/
  | eigenZaak
  deriving DecidableEq, Repr

/-- Art. 1:18 lid 2 en 3, 1:18a lid 5 en 1:18c lid 1 en 2: mag de akte worden opgemaakt? De gegevens zijn eerst nagezocht in de
basisregistratie personen, gratis; de ambtenaar vraagt stukken als hij die nodig vindt. -/
@[artikel "1:18" 2, artikel "1:18" 3, artikel "1:18a" 5, artikel "1:18c" 1, artikel "1:18c" 2]
def art1_18c_weigering (partijen : List Aktepartij) (bescheidenGenoegzaam strijdMetOpenbareOrde : Bool) : Option Akteweigering :=
  if partijen.any (·.isDeAmbtenaarZelf) then some .eigenZaak
  else if !bescheidenGenoegzaam then some .bescheiden
  else if strijdMetOpenbareOrde then some .openbareOrde else none

/-- Art. 1:18c lid 3: een weigering op grond van lid 1 of 2 is schriftelijk en gemotiveerd, noemt de weg naar de rechter (art. 1:27) en gaat in
afschrift naar de Immigratie- en Naturalisatiedienst. **Voor de ambtenaar die zelf partij is schrijft de wet geen mededeling voor.** -/
@[artikel "1:18c" 3]
def Akteweigering.schriftelijkeMededeling : Akteweigering → Bool
  | .eigenZaak => false
  | _ => true

/-- Art. 1:18b lid 1: de eisen aan het systeem voor elektronische aangifte en akten. -/
@[artikel "1:18b" 1]
structure ElektronischSysteem where
  identiteitVastTeStellen : Bool
  vertrouwelijk : Bool
  /-- Onder c, over "elektronische akten als bedoeld in artikel 18, vierde lid". Dat lid geldt nog niet. -/
  opslagToegankelijkEnOngewijzigd : Bool
  volledigEnBeveiligd : Bool
  deriving DecidableEq, Repr

@[artikel "1:18b" 1]
def ElektronischSysteem.voldoet (s : ElektronischSysteem) : Bool :=
  s.identiteitVastTeStellen && s.vertrouwelijk && s.opslagToegankelijkEnOngewijzigd && s.volledigEnBeveiligd

/-- Art. 1:18d lid 1, 3 en 4: een verloren of verminkte akte wordt vervangen door een afschrift van het dubbel, dat in haar plaats treedt; de lijst komt in
de Staatscourant. De minister kan nadere regels geven (lid 6). -/
@[artikel "1:18d" 1, artikel "1:18d" 3, artikel "1:18d" 4, artikel "1:18d" 6]
def art1_18d_vervangen {A : Type} (akte : Option A) (dubbel : Option A) : Option A := akte <|> dubbel

/-- Art. 1:18d lid 5: wie de vervanging betaalt. -/
@[artikel "1:18d" 5]
inductive Vervangingskosten where
  | staat
  | gemeente
  deriving DecidableEq, Repr

@[artikel "1:18d" 5]
def art1_18d_lid5_kosten (bewaardDoorGemeente : Bool) : Vervangingskosten := if bewaardDoorGemeente then .gemeente else .staat

/-! ## Bewijskracht (art. 1:22 en 1:22a) -/

/-- Wat een akte van de burgerlijke stand meldt. -/
@[artikel "1:22" 1, artikel "1:22" 2]
inductive Aktefeit where
  /-- Plaats, dag, uur, moeder en geslacht van het kind; ook de plaats waar een vondeling is aangetroffen. -/
  | geboorteUitMoeder
  | overlijden
  /-- Bij een gevonden lijk (art. 1:19f lid 2) staat alleen het vinden vast. -/
  | vindenLijk
  /-- Al het andere, zoals wie de vader is. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 1:22: bewijst de akte dit feit tegenover iedereen? Voor de rest geldt de gewone kracht van een authentieke akte (lid 3; het
bewijsrecht staat in het Wetboek van Burgerlijke Rechtsvordering). -/
@[artikel "1:22" 1, artikel "1:22" 2, artikel "1:22" 3]
def Aktefeit.bewijstTegenIedereen : Aktefeit → Bool
  | .overig => false
  | _ => true

/-- **De geboorteakte bewijst tegenover iedereen wie de moeder is, niet wie de vader is.** -/
theorem art1_22_moederNietVader : Aktefeit.geboorteUitMoeder.bewijstTegenIedereen = true ∧ Aktefeit.overig.bewijstTegenIedereen = false := ⟨rfl, rfl⟩

/-- Art. 1:22: hoeveel bewijst de akte? Voor "het overige" zoveel als elke authentieke akte (lid 3, met art. 157 Rv): dwingend voor wat de ambtenaar
zelf waarnam, tegenover derden niet voor wat een ander hem vertelde. -/
@[artikel "1:22" 1, artikel "1:22" 2, artikel "1:22" 3]
def Aktefeit.kracht (f : Aktefeit) (deel : WetboekVanBurgerlijkeRechtsvordering.Aktedeel) (t : WetboekVanBurgerlijkeRechtsvordering.Tegenover) :
    WetboekVanBurgerlijkeRechtsvordering.Bewijskracht :=
  if f.bewijstTegenIedereen then .dwingend else WetboekVanBurgerlijkeRechtsvordering.Aktesoort.authentiek.kracht deel t

/-- **Wie de moeder is, staat vast ook al heeft de ambtenaar de geboorte niet gezien.** Andere verklaringen in de akte binden een derde niet. -/
theorem art1_22_verklaringTegenDerde (vrij : Bool) : Aktefeit.geboorteUitMoeder.kracht (.partijverklaring vrij) .derde = .dwingend ∧
    Aktefeit.overig.kracht (.partijverklaring vrij) .derde = .vrij := ⟨rfl, by cases vrij <;> rfl⟩

/-- Art. 1:22a: een bevoegd afgegeven afschrift bewijst evenveel als het origineel, tot blijkt dat het afwijkt. -/
@[artikel "1:22a"]
def art1_22a_alsOrigineel (wettigeVorm bevoegdeBewaarder afwijkingBewezen : Bool) : Bool := wettigeVorm && bevoegdeBewaarder && !afwijkingBewezen

/-! ## Openbaarheid (art. 1:23–1:23c) -/

/-- Wie de akte zelf wil zien. -/
@[artikel "1:23a"]
inductive Inzager where
  | bewaarder
  | openbaarMinisterie
  | rechter
  | burger
  deriving DecidableEq, Repr

/-- Art. 1:23a: wie de akte zelf inziet of zich laat overleggen. -/
@[artikel "1:23a"]
def Inzager.mag : Inzager → Bool
  | .burger => false
  | _ => true

/-- Wat iemand aan de balie vraagt (art. 1:23b). -/
@[artikel "1:23b" 1, artikel "1:23b" 2]
inductive Aktestuk where
  /-- Uit een akte van geboorte, huwelijk, partnerschap, omzetting of overlijden, zonder de afstamming. -/
  | uittreksel
  /-- Afschrift van zo'n akte of van een erkenning of ontkenning: daaruit blijkt de afstamming wel. -/
  | afschriftPersoonlijk
  /-- Afschrift van een andere akte. -/
  | afschriftOverig
  deriving DecidableEq, Repr

/-- Art. 1:23b lid 1–3: wordt het stuk afgegeven? Een verzoek gaat altijd over bepaalde personen. Weigert de ambtenaar, dan schrijft hij waarom
(lid 5). -/
@[artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:23b" 3, artikel "1:23b" 5]
def Aktestuk.afgeven (bepaaldePersoon gerechtvaardigdBelang : Bool) : Aktestuk → Bool
  | .uittreksel | .afschriftOverig => bepaaldePersoon
  | .afschriftPersoonlijk => bepaaldePersoon && gerechtvaardigdBelang

/-- **De akten heten openbaar (art. 1:23), maar een burger mag ze niet inzien**: hij krijgt een uittreksel zonder afstamming, en een
afschrift alleen met een gerechtvaardigd belang. -/
@[artikel "1:23"]
theorem art1_23_openbaarMaarNietInTeZien :
    Inzager.burger.mag = false ∧ Aktestuk.uittreksel.afgeven true false = true ∧ Aktestuk.afschriftPersoonlijk.afgeven true false = false := ⟨rfl, rfl, rfl⟩

/-- Art. 1:23c: het dubbel is openbaar zolang het bij de ambtenaar ligt. -/
@[artikel "1:23c"]
def art1_23c_dubbelOpenbaar (bijAmbtenaar : Bool) : Bool := bijAmbtenaar

/-! ## Aanvullen en verbeteren (art. 1:24–1:24b) -/

/-- Wat er aan een register mankeert. -/
@[artikel "1:24" 1, artikel "1:24a"]
inductive Registerfout where
  | akteOntbreekt
  | akteTenOnrechte
  | onvolledigOfMisslag
  /-- Kennelijke schrijf- of spelfout of kennelijke misslag. -/
  | kennelijk
  deriving DecidableEq, Repr

/-- Art. 1:24 lid 1 en 1:24a: is de rechtbank nodig? Alleen een kennelijke fout herstelt de ambtenaar zelf. De rechtbank kan een verbetering meteen
ook elders in Nederland en in Bonaire, Sint Eustatius en Saba bevelen; de ambtenaar moet een collega inlichten. -/
@[artikel "1:24" 1, artikel "1:24a"]
def Registerfout.rechtbankNodig : Registerfout → Bool
  | .kennelijk => false
  | _ => true

/-- Art. 1:24b: hoe het herstel in het register komt. -/
@[artikel "1:24b" 1, artikel "1:24b" 2]
inductive Herstelwijze where
  | nieuweAkte
  | latereVermelding
  deriving DecidableEq, Repr

@[artikel "1:24b" 1, artikel "1:24b" 2]
def Registerfout.herstel : Registerfout → Herstelwijze
  | .akteOntbreekt => .nieuweAkte
  | _ => .latereVermelding

/-- De griffier wacht drie maanden na de beschikking met het afschrift aan de ambtenaar (art. 1:24 lid 2, en ook 1:20e lid 1 en 1:25f lid 1). -/
@[artikel "1:24" 2, artikel "1:20e" 1, artikel "1:25f" 1]
def art1_24_lid2_verzendenVanaf (beschikking : Dag) : Dag := Kalender.maandenLater beschikking 3

end Wetgeving.BurgerlijkWetboek
