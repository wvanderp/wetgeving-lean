import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H01.Begrippen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Wiv 2017: de toetsingscommissie en de commissie van toezicht (art. 33–35, 97–103, 105, 106 en 170)

Bron: zie `H01/Begrippen.lean`.

Art. 33 lid 4 verklaart voor de toetsingscommissie bijna alle regels over leden van de commissie van toezicht van toepassing.
De regels staan hier daarom één keer, met het verschil per college.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- De colleges waarin de wet leden laat benoemen (art. 33 lid 1, 97 en 98). -/
@[artikel "33" 1, artikel "97" 1, artikel "97" 2]
inductive College where
  | toetsingscommissie
  | afdelingToezicht
  | afdelingKlachtbehandeling
  deriving DecidableEq, Repr

/-- Hoort het college bij de commissie van toezicht? -/
@[artikel "97" 1, artikel "97" 2]
def College.commissieVanToezicht : College → Bool
  | .toetsingscommissie => false
  | _ => true

/-! ## Taken (art. 32 en 97) -/

/-- Wat er te controleren valt. -/
@[artikel "32" 2, artikel "97" 3, artikel "97" 4]
inductive Controletaak where
  /-- Art. 32 lid 2: is een toestemming rechtmatig? Vooraf en bindend. -/
  | toestemmingToetsen
  /-- Art. 97 lid 3 onder a. -/
  | rechtmatigheidUitvoering
  /-- Onder b en c. -/
  | ministersAdviseren
  /-- Onder d: art. 14 lid 4 van de Rijkswet op het Nederlanderschap. -/
  | intrekkingNederlanderschap
  /-- Art. 97 lid 4. -/
  | klachten
  | misstanden
  deriving DecidableEq, Repr

/-- Welk college de taak heeft. -/
@[artikel "32" 2, artikel "97" 3, artikel "97" 4]
def Controletaak.college : Controletaak → College
  | .toestemmingToetsen => .toetsingscommissie
  | .rechtmatigheidUitvoering | .ministersAdviseren | .intrekkingNederlanderschap => .afdelingToezicht
  | .klachten | .misstanden => .afdelingKlachtbehandeling

/-- Kan het oordeel de minister binden? Een toetsingsoordeel altijd (art. 32 lid 2), een klachtoordeel ook (art. 124 lid 5).
De afdeling toezicht doet alleen aanbevelingen (art. 113 lid 3), en bij een misstand is er een oordeel met aanbevelingen
(art. 131 lid 6). -/
@[artikel "32" 2, artikel "113" 3, artikel "124" 5, artikel "131" 6]
def Controletaak.bindend : Controletaak → Bool
  | .toestemmingToetsen | .klachten => true
  | _ => false

/-- **Wie het breedste toezicht heeft, kan niets afdwingen.** Geen taak van de afdeling toezicht eindigt in een bindend
oordeel; een klager kan via de klachtafdeling wel een onderzoek laten stoppen. -/
theorem toezicht_nietBindend (t : Controletaak) (h : t.college = .afdelingToezicht) : t.bindend = false ∧
    Controletaak.klachten.bindend = true := by
  cases t <;> first | exact ⟨rfl, rfl⟩ | (exfalso; revert h; decide)

/-! ## Benoeming (art. 33, 98 en 99) -/

/-- De juridische achtergrond van een lid. -/
@[artikel "33" 2, artikel "99" 3]
structure Achtergrond where
  /-- Art. 99 lid 3 en 4: bachelor en master, of doctoraal, op het gebied van het recht, of een gelijkgestelde graad. -/
  rechtenstudie : Bool
  /-- Art. 33 lid 2: jaren als rechterlijk ambtenaar, per ambt. -/
  rechterlijkeAmbten : List (WetOpDeRechterlijkeOrganisatie.Ambt × Nat) := []
  /-- Art. 33 lid 2: jaren als lid (met rechtspraak belast) van de Afdeling bestuursrechtspraak, het CBb of de CRvB. -/
  hoogsteBestuursrechter : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 33 lid 2: ten minste zes jaar rechter geweest. De wet eist zes jaar in "de functie" van rechterlijk ambtenaar met
rechtspraak belast; we tellen jaren in verschillende rechterlijke ambten op, maar niet jaren bij de rijksrechter en bij een
bestuursrechter samen ("dan wel"). -/
@[artikel "33" 2]
def Achtergrond.zesJaarRechter (a : Achtergrond) : Bool :=
  decide (6 ≤ ((a.rechterlijkeAmbten.filter (·.1.metRechtspraakBelast)).map (·.2)).sum) || a.hoogsteBestuursrechter.any (6 ≤ ·)

/-- **Een officier van justitie telt niet als rechter.** Hoe lang hij het ook was, hij kan niet een van de twee rechterlijke
leden of voorzitter van de toetsingscommissie zijn. -/
theorem art33_lid2_geenOfficier (n m : Nat) (r : Bool) :
    (Achtergrond.mk r [(.officier, n), (.advocaatGeneraal, m)] []).zesJaarRechter = false ∧
      (Achtergrond.mk r [(.rechter, 4), (.raadsheer, 2)] []).zesJaarRechter = true := by
  constructor <;> rfl

/-- Voldoet een lid aan de juridische eis van zijn college? Voor de toetsingscommissie zes jaar rechter, voor de commissie
van toezicht een rechtenstudie. -/
@[artikel "33" 2, artikel "99" 3]
def College.kwalificatie (c : College) (a : Achtergrond) : Bool :=
  match c with
  | .toetsingscommissie => a.zesJaarRechter
  | _ => a.rechtenstudie

/-- De eerste in de lijst is de voorzitter. Art. 33 lid 1 en 2, 98 en 99 lid 3: de samenstelling. Bij de toetsingscommissie
en de afdeling toezicht zijn er drie leden, van wie er twee, onder wie de voorzitter, gekwalificeerd zijn. Bij de
klachtafdeling zijn er ten minste drie en moeten allen het zijn. -/
@[artikel "33" 1, artikel "33" 2, artikel "98" 1, artikel "98" 2, artikel "99" 3]
def College.samenstellingInOrde (c : College) (leden : List Achtergrond) : Bool :=
  match c, leden with
  | _, [] => false
  | .afdelingKlachtbehandeling, l => decide (3 ≤ l.length) && l.all c.kwalificatie
  | _, voorzitter :: rest => decide (rest.length = 2) && c.kwalificatie voorzitter && rest.any c.kwalificatie

/-- In de afdeling toezicht is plaats voor één lid zonder rechtenstudie, bijvoorbeeld een technicus; bij klachten niet. -/
theorem art99_lid3_technicus :
    let jurist : Achtergrond := { rechtenstudie := true }
    let technicus : Achtergrond := { rechtenstudie := false }
    College.afdelingToezicht.samenstellingInOrde [jurist, jurist, technicus] = true ∧
      College.afdelingToezicht.samenstellingInOrde [technicus, jurist, jurist] = false ∧
      College.afdelingKlachtbehandeling.samenstellingInOrde [jurist, jurist, technicus] = false := by decide

/-- Een voorgenomen benoeming. -/
@[artikel "33", artikel "98", artikel "99"]
structure Benoeming where
  college : College
  koninklijkBesluit : Bool
  /-- Voordracht van de betrokken ministers. -/
  voordrachtVan : List Minister
  /-- Art. 99 lid 1: het aantal personen op de voordracht van de Tweede Kamer. -/
  opVoordrachtKamer : Nat
  gekozenUitVoordracht : Bool
  /-- Art. 99 lid 6. -/
  nederlander : Bool
  /-- Art. 99 lid 8. -/
  ongewensteBetrekking : Bool := false
  /-- Art. 33 lid 3 en 99 lid 7: lidmaatschappen van andere colleges uit deze wet. -/
  anderLidmaatschap : List College := []
  /-- Art. 33 lid 1 en 98: eerdere benoemingen in dezelfde functie. -/
  eerdereBenoemingen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 33 lid 3 en 99 lid 7: wie toestemmingen toetst, houdt niet ook toezicht, en omgekeerd. -/
@[artikel "33" 3, artikel "99" 7]
def College.onverenigbaar (a b : College) : Bool := a.commissieVanToezicht != b.commissieVanToezicht

/-- **Vooraf toetsen en achteraf controleren zijn gescheiden.** De twee bepalingen, elk voor de eigen leden geschreven, zijn
elkaars spiegelbeeld. -/
theorem onverenigbaar_symmetrisch (a b : College) : a.onverenigbaar b = b.onverenigbaar a ∧
    College.toetsingscommissie.onverenigbaar .afdelingToezicht = true ∧
      College.toetsingscommissie.onverenigbaar .afdelingKlachtbehandeling = true := by
  cases a <;> cases b <;> decide

@[artikel "33" 1, artikel "33" 3, artikel "33" 4, artikel "98" 1, artikel "98" 2, artikel "99" 1, artikel "99" 6, artikel
  "99" 7, artikel "99" 8]
def Benoeming.geldig (b : Benoeming) : Bool :=
  b.koninklijkBesluit && betrokkenMinisters.all (b.voordrachtVan.contains ·) && decide (3 ≤ b.opVoordrachtKamer) &&
    b.gekozenUitVoordracht &&
    b.nederlander && !b.ongewensteBetrekking && !b.anderLidmaatschap.any (b.college.onverenigbaar ·) &&
      decide (b.eerdereBenoemingen ≤ 1)

/-- **De ministers kiezen hun toezichthouder niet alleen.** Zonder voordracht van de Tweede Kamer met ten minste drie namen
is er geen geldige benoeming, voor geen van de colleges. -/
theorem art99_kamerNodig (b : Benoeming) (h : b.opVoordrachtKamer < 3 ∨ b.gekozenUitVoordracht = false) : b.geldig = false := by
  rcases h with h | h
  · have : ¬ 3 ≤ b.opVoordrachtKamer := by omega
    simp [Benoeming.geldig, this]
  · simp [Benoeming.geldig, h]

/-- Art. 33 lid 1 en 98: een benoeming duurt zes jaar. -/
@[artikel "33" 1, artikel "98" 1, artikel "98" 2]
def benoemingEindigt (benoemd : Dag) : Dag := (Termijn.jaren 6).eind benoemd

/-- Art. 100 onder h: ontslag met ingang van de eerste dag van de maand na die waarin het lid zeventig wordt. -/
@[artikel "100"]
def zeventigOntslag (geboren : Datum) : Datum :=
  if geboren.maand = 12 then ⟨geboren.jaar + 71, 1, 1⟩ else ⟨geboren.jaar + 70, geboren.maand + 1, 1⟩

/-- Tot wanneer een lid uiterlijk zit, na zijn eerste benoeming en zoveel herbenoemingen (ten hoogste één). -/
@[artikel "33" 1, artikel "98" 1, artikel "98" 2, artikel "100"]
def uiterlijkeZittingsdag (benoemd : Dag) (herbenoemd : Bool) (geboren : Datum) : Dag :=
  min (if herbenoemd then benoemingEindigt (benoemingEindigt benoemd) else benoemingEindigt benoemd) (zeventigOntslag geboren).nr

/-- Twaalf jaar is het langst; wie op zijn 64e wordt herbenoemd, haalt het einde van zijn tweede termijn niet altijd. Een
verjaardag in december valt in de volgende maand én het volgende jaar. -/
theorem zittingsduur :
    uiterlijkeZittingsdag (Datum.nr ⟨2018, 5, 1⟩) true ⟨1970, 1, 1⟩ = Datum.nr ⟨2030, 5, 1⟩ ∧
      uiterlijkeZittingsdag (Datum.nr ⟨2018, 5, 1⟩) true ⟨1957, 12, 31⟩ = Datum.nr ⟨2028, 1, 1⟩ := by decide +kernel

/-- Art. 170: wie bij de inwerkingtreding al lid van de commissie van toezicht was, maakt zijn lopende termijn af. -/
@[artikel "170"]
def art170_blijftTot (benoemdOnderOudeWet : Dag) : Dag := benoemingEindigt benoemdOnderOudeWet

/-- De overgang schept geen extra termijn: het lid zit tot dezelfde dag als zonder de nieuwe wet. -/
theorem art170_geenExtra (d : Dag) (g : Datum) : uiterlijkeZittingsdag d false g ≤ art170_blijftTot d := Nat.min_le_left _ _

/-- Art. 99 lid 5: eed of belofte van zuivering en van trouw aan de Grondwet, vóór de aanvaarding, bij de minister-president. -/
@[artikel "99" 5]
def magAmbtAanvaarden (b : Benoeming) (zuivering trouwGrondwet : Bool) (inHandenVan : Minister) : Bool :=
  b.geldig && zuivering && trouwGrondwet && inHandenVan == Taakdrager.coordinator.minister

theorem art99_lid5_eed (b : Benoeming) (z : Bool) (m : Minister) : magAmbtAanvaarden b z false m = false := by
  simp [magAmbtAanvaarden]

/-! ## Ontslag en non-activiteit (art. 100 en 101) -/

/-- Hoe definitief een rechterlijke uitspraak is. -/
inductive Onherroepelijkheid where
  | onherroepelijk | nogNiet
  deriving DecidableEq, Repr

/-- Wat er met een lid aan de hand kan zijn (art. 100 en 101). -/
@[artikel "100", artikel "101" 1, artikel "101" 2]
inductive Ledenomstandigheid where
  | eigenVerzoek                                    -- 100 onder a
  | blijvendOngeschikt                              -- b
  | ongewensteBetrekking                            -- c
  | nederlanderschapVerloren                        -- d
  | veroordeeldOfMaatregel (u : Onherroepelijkheid) -- e en 101 lid 1 onder b
  | curateleFaillissementOfGijzeling (u : Onherroepelijkheid)  -- f en 101 lid 1 onder c
  /-- g: ernstig nadeel voor het vertrouwen, naar het oordeel van de ministers samen; `kamerGehoord`: de Tweede Kamer. -/
  | vertrouwenGeschaad (kamerGehoord : Bool)
  | zeventig                                        -- h
  | voorlopigeHechtenis                             -- 101 lid 1 onder a
  | vervolgdWegensMisdrijf                          -- 101 lid 2
  /-- 101 lid 2: een ander ernstig vermoeden van feiten die tot ontslag kunnen leiden. -/
  | anderErnstigVermoeden
  deriving DecidableEq, Repr

/-- Het gevolg voor het lid. -/
inductive Ledengevolg where
  | ontslag
  | verplichtNonActief
  | kanNonActief
  | geen
  deriving DecidableEq, Repr

/-- Art. 100 en 101 lid 1 en 2 (via art. 33 lid 4 ook voor de toetsingscommissie). -/
@[artikel "33" 4, artikel "100", artikel "101" 1, artikel "101" 2]
def Ledenomstandigheid.gevolg : Ledenomstandigheid → Ledengevolg
  | .veroordeeldOfMaatregel .nogNiet | .curateleFaillissementOfGijzeling .nogNiet | .voorlopigeHechtenis => .verplichtNonActief
  | .vervolgdWegensMisdrijf | .anderErnstigVermoeden => .kanNonActief
  | .vertrouwenGeschaad false => .geen
  | _ => .ontslag

/-- **Kritiek alleen is geen grond.** De ministers kunnen een lid wegens verloren vertrouwen pas laten ontslaan nadat de
Tweede Kamer is gehoord. De Kamer hoeft niet in te stemmen. -/
theorem art100_g_kamer : (Ledenomstandigheid.vertrouwenGeschaad false).gevolg = .geen ∧
    (Ledenomstandigheid.vertrouwenGeschaad true).gevolg = .ontslag := by decide

/-- Zodra de uitspraak onherroepelijk wordt, gaat non-activiteit over in ontslag. -/
theorem nonActief_wordtOntslag :
    ([Onherroepelijkheid.nogNiet,
      .onherroepelijk].map fun u => (Ledenomstandigheid.veroordeeldOfMaatregel u).gevolg) = [.verplichtNonActief, .ontslag] ∧
      ([Onherroepelijkheid.nogNiet,
        .onherroepelijk].map fun u => (Ledenomstandigheid.curateleFaillissementOfGijzeling u).gevolg) =
        [.verplichtNonActief, .ontslag] := by decide

/-- Art. 101 lid 3: de facultatieve non-activiteit eindigt na drie maanden, met telkens ten hoogste drie maanden verlenging.
De ministers beëindigen haar zodra de grond vervalt. -/
@[artikel "101" 3]
def art101_lid3_eind (begin_ : Dag) (verlengingen : Nat) (grondVervallen : Option Dag) : Dag :=
  let vast := (Termijn.maanden (3 + 3 * verlengingen)).eind begin_
  (grondVervallen.map (min vast)).getD vast

/-- Een lid tegen wie de vervolging stopt, keert meteen terug, ook als de termijn nog loopt. Zonder verlenging is het na drie
maanden voorbij. -/
theorem art101_lid3_terug :
    art101_lid3_eind (Datum.nr ⟨2024, 1, 10⟩) 0 none = Datum.nr ⟨2024, 4, 10⟩ ∧
      art101_lid3_eind (Datum.nr ⟨2024, 1, 10⟩) 3 (some (Datum.nr ⟨2024, 2, 1⟩)) = Datum.nr ⟨2024, 2, 1⟩ := by decide +kernel

/-! ## Secretariaat, werkwijze en openbaarheid (art. 34, 35, 102, 103, 105 en 106) -/

/-- Waarover wordt besloten (art. 34 lid 2 en 103 lid 2). -/
@[artikel "34" 2, artikel "103" 2]
inductive Secretariaatshandeling where
  | aangaan
  | beeindigen
  deriving DecidableEq, Repr

/-- Een arbeidsovereenkomst met iemand van het secretariaat, aangaan of beëindigen (art. 34 en 103). -/
@[artikel "34", artikel "103" 2]
structure Secretariaatsbesluit where
  handeling : Secretariaatshandeling
  koninklijkBesluit : Bool
  voordrachtVan : List Minister
  aanbevelingVoorzitter : Bool
  /-- De voorzitter zegt op grond van art. 7:677 BW onmiddellijk op om een dringende reden. -/
  opzeggingDringendeReden : Bool := false
  /-- Bij koninklijk besluit is dit geval uitgezonderd. -/
  uitgezonderd : Bool := false
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "7:677" voor Secretariaatsbesluit omdat "art. 34 en 103 lid 2: opzegging wegens een dringende reden"

/-- Art. 34 lid 1–3 en 103 lid 1–3. De uitzondering voor art. 7:677 BW geldt alleen bij "beëindiging van de arbeidsovereenkomst". -/
@[artikel "34" 1, artikel "34" 2, artikel "34" 3, artikel "103" 1, artikel "103" 2, artikel "103" 3]
def Secretariaatsbesluit.inOrde (s : Secretariaatsbesluit) : Bool :=
  (s.handeling == .beeindigen && s.opzeggingDringendeReden) || s.uitgezonderd ||
    (s.koninklijkBesluit && betrokkenMinisters.all (s.voordrachtVan.contains ·) && s.aanbevelingVoorzitter)

/-- De ministers kunnen niemand van het secretariaat aanstellen of ontslaan buiten de voorzitter om, tenzij een koninklijk
besluit het geval uitzondert. -/
theorem secretariaat_voorzitter (s : Secretariaatsbesluit) (h1 : s.opzeggingDringendeReden = false) (h2 : s.uitgezonderd = false)
    (h : s.inOrde = true) : s.aanbevelingVoorzitter = true := by simp_all [Secretariaatsbesluit.inOrde]

/-- **De voorzitter kan iemand alleen ontslaan, maar niemand alleen aannemen.** Een dringende reden maakt het koninklijk besluit alleen bij de beëindiging overbodig; bij het aangaan blijven het besluit, de voordracht van alle betrokken ministers en de aanbeveling nodig. -/
theorem secretariaat_aangaan (s : Secretariaatsbesluit) (h1 : s.handeling = .aangaan) (h2 : s.uitgezonderd = false) (h : s.inOrde = true) :
    s.koninklijkBesluit = true ∧ (∀ m ∈ betrokkenMinisters, m ∈ s.voordrachtVan) ∧ s.aanbevelingVoorzitter = true := by
  have n : (Secretariaatshandeling.aangaan == .beeindigen) = false := rfl
  simp only [Secretariaatsbesluit.inOrde, h1, h2, n, Bool.false_and, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Art. 34 lid 4: wie de Staat vertegenwoordigt bij een arbeidsovereenkomst met het secretariaat, als de Comptabiliteitswet 2016 dat
anders aan de minister laat. Art. 103 heeft zo'n lid niet. -/
@[artikel "34" 4]
def College.voorzitterVertegenwoordigtStaat (c : College) : Bool := !c.commissieVanToezicht

/-- Alleen de voorzitter van de toetsingscommissie tekent zelf namens de Staat; die van de commissie van toezicht niet. -/
theorem art34_lid4_verschil (c : College) : c.voorzitterVertegenwoordigtStaat = true ↔ c = .toetsingscommissie := by
  cases c <;> decide

vereist Comptabiliteitswet2016 art "4.6" lid 1 voor College.voorzitterVertegenwoordigtStaat omdat "art. 34 lid 4: afwijking"

/-- Wat over een commissie openbaar is (art. 35 lid 1 en 2, 99 lid 9, 105 en 106). -/
@[artikel "35" 1, artikel "35" 2, artikel "99" 9, artikel "105", artikel "106"]
inductive Commissiestuk where
  /-- Het reglement van orde (toetsingscommissie) of de regeling van de werkzaamheden (commissie van toezicht); in de
  Staatscourant. -/
  | reglement
  | nevenbetrekkingen
  | vergadering
  deriving DecidableEq, Repr

@[artikel "35" 1, artikel "35" 2, artikel "99" 9, artikel "105", artikel "106"]
def Commissiestuk.openbaar : Commissiestuk → Bool
  | .vergadering => false
  | _ => true

/-- Wie controleert en hoe, is openbaar; wat er wordt besproken niet. -/
theorem commissie_openbaarheid (s : Commissiestuk) : s.openbaar = false ↔ s = .vergadering := by cases s <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
