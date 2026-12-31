import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen

/-!
# Burgerlijk Wetboek Boek 3, titel 1, afdeling 1A en 1B: elektronisch verkeer en administratie (art. 3:15a–3:15j)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Art. 3:15b is vervallen; art. 3:15c staat bij `Schakelbepaling` in `Goederen.lean`. De administratieplicht van een rechtspersoon (art. 2:10) staat in `Boek2/Administratie.lean`; art. 3:15i rekent ermee.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De elektronische handtekening (art. 3:15a) -/

/-- De drie soorten uit art. 3 van de eIDAS-verordening. -/
@[artikel "3:15a"]
inductive ElektronischeHandtekening where
  /-- Onderdeel 12. -/
  | gekwalificeerd
  /-- Onderdeel 11. -/
  | geavanceerd
  /-- Onderdeel 10. -/
  | gewoon
  deriving DecidableEq, Repr

vereist VerordeningEIDAS art "3" voor ElektronischeHandtekening omdat "art. 3:15a: de drie soorten handtekening"

/-- Art. 3:15a: heeft de handtekening dezelfde rechtsgevolgen als een handgeschreven? Een gekwalificeerde altijd; de andere twee als de methode voldoende betrouwbaar is voor het doel en de omstandigheden. -/
@[artikel "3:15a"]
def art3_15a_alsHandgeschreven (h : ElektronischeHandtekening) (methodeVoldoendeBetrouwbaar : Bool) : Bool := h == .gekwalificeerd || methodeVoldoendeBetrouwbaar

/-- **Geavanceerd geeft in deze bepaling geen voorsprong op gewoon**: beide staan of vallen met dezelfde toets. -/
theorem art3_15a_geavanceerd (b : Bool) : art3_15a_alsHandgeschreven .geavanceerd b = art3_15a_alsHandgeschreven .gewoon b := rfl

/-! ## Diensten van de informatiemaatschappij (art. 3:15d–3:15f) -/

/-- Art. 3:15d lid 3: een dienst van de informatiemaatschappij. -/
@[artikel "3:15d" 3]
structure Dienst where
  gewoonlijkTegenVergoeding : Bool
  geheelElektronisch : Bool
  /-- Op afstand: partijen zijn niet tegelijk op dezelfde plaats. -/
  opAfstand : Bool
  opIndividueelVerzoek : Bool
  deriving DecidableEq, Repr

@[artikel "3:15d" 3]
def Dienst.informatiemaatschappij (d : Dienst) : Bool := d.gewoonlijkTegenVergoeding && d.geheelElektronisch && d.opAfstand && d.opIndividueelVerzoek

/-- Een radio-uitzending is geen dienst van de informatiemaatschappij: niemand vraagt haar individueel aan. -/
example : Dienst.informatiemaatschappij ⟨true, true, true, false⟩ = false := rfl

/-- Wat de dienstverlener over zichzelf bekendmaakt (art. 3:15d lid 1). -/
@[artikel "3:15d" 1]
inductive Dienstgegeven where
  /-- a: identiteit en adres van vestiging zijn twee gegevens. -/
  | identiteit | adresVanVestiging
  /-- b: gegevens voor snel contact, met het elektronische postadres erbij. -/
  | snelContactMetEmail
  /-- c: het register en het inschrijvingsnummer, of een vergelijkbaar middel ter identificatie. -/
  | registerinschrijving
  /-- d. -/
  | toezichthouder
  /-- e, eerste streepje: de beroepsvereniging of -organisatie waarbij hij is ingeschreven. -/
  | beroepsvereniging
  /-- e, tweede streepje: de beroepstitel en de EU- of EER-staat waar die is toegekend. -/
  | beroepstitelEnStaat
  /-- e, derde streepje: een verwijzing naar de beroepsregels in Nederland en hoe men daarbij komt. -/
  | beroepsregels
  /-- f. -/
  | btwNummer
  deriving DecidableEq, Repr

/-- Alle gegevens van art. 3:15d lid 1. -/
@[artikel "3:15d" 1]
def Dienstgegeven.alle : List Dienstgegeven :=
  [.identiteit, .adresVanVestiging, .snelContactMetEmail, .registerinschrijving, .toezichthouder, .beroepsvereniging, .beroepstitelEnStaat, .beroepsregels, .btwNummer]

/-- Welke omstandigheden een gegeven verplicht maken. -/
@[artikel "3:15d" 1]
structure Dienstverlener where
  ingeschrevenInRegister : Bool := false
  vergunningplichtig : Bool := false
  gereglementeerdBeroep : Bool := false
  /-- Onder e, eerste streepje: hij is bij een beroepsvereniging of -organisatie ingeschreven. -/
  ingeschrevenBijBeroepsorganisatie : Bool := false
  btwPlichtig : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:15d" 1]
def Dienstgegeven.verplicht (v : Dienstverlener) : Dienstgegeven → Bool
  | .identiteit | .adresVanVestiging | .snelContactMetEmail => true
  | .registerinschrijving => v.ingeschrevenInRegister
  | .toezichthouder => v.vergunningplichtig
  | .beroepsvereniging => v.gereglementeerdBeroep && v.ingeschrevenBijBeroepsorganisatie
  | .beroepstitelEnStaat | .beroepsregels => v.gereglementeerdBeroep
  | .btwNummer => v.btwPlichtig

/-- Hoe een prijs in de dienst is aangeduid (art. 3:15d lid 2). -/
@[artikel "3:15d" 2]
structure Prijsaanduiding where
  duidelijkEnOndubbelzinnig : Bool := true
  /-- Uitdrukkelijk vermeld of er belasting bij is inbegrepen. -/
  vermeldtOfBelasting : Bool := true
  /-- Uitdrukkelijk vermeld of er leveringskosten bij zijn inbegrepen. -/
  vermeldtOfLeveringskosten : Bool := true
  /-- Het is mogelijk te vermelden welke belasting en kosten dat zijn. -/
  welkeIsMogelijk : Bool := true
  vermeldtWelke : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:15d lid 2: "of, en zo mogelijk welke, belasting en leveringskosten daarbij inbegrepen zijn". -/
@[artikel "3:15d" 2]
def Prijsaanduiding.voldoet (p : Prijsaanduiding) : Bool :=
  p.duidelijkEnOndubbelzinnig && p.vermeldtOfBelasting && p.vermeldtOfLeveringskosten && (!p.welkeIsMogelijk || p.vermeldtWelke)

/-- Een dienst zoals de verlener hem aanbiedt (art. 3:15d lid 1 en 2). -/
@[artikel "3:15d" 1, artikel "3:15d" 2]
structure Dienstaanbod where
  dienst : Dienst
  verlener : Dienstverlener := {}
  /-- Wat de gebruikers van de dienst over de verlener te zien krijgen. -/
  getoond : List Dienstgegeven
  /-- Lid 1: "gemakkelijk, rechtstreeks en permanent toegankelijk". -/
  toegankelijk : Bool := true
  /-- Lid 2: de prijzen die in de dienst staan. -/
  prijzen : List Prijsaanduiding := []
  deriving DecidableEq, Repr

/-- Art. 3:15d lid 1 en 2: voldoet de verlener? Bij een dienst van de informatiemaatschappij (lid 3) staan alle verplichte gegevens er, goed toegankelijk, en voldoet elke prijs. Voor een andere dienst geldt het artikel niet. -/
@[artikel "3:15d" 1, artikel "3:15d" 2]
def art3_15d_voldaan (a : Dienstaanbod) : Bool := !a.dienst.informatiemaatschappij ||
  (Dienstgegeven.alle.all (fun g => !g.verplicht a.verlener || a.getoond.contains g) && a.toegankelijk && a.prijzen.all (·.voldoet))

/-- **Eén verplicht gegeven weglaten is genoeg om niet te voldoen**, wat er verder ook staat. -/
theorem art3_15d_ietsWeg (a : Dienstaanbod) (g : Dienstgegeven) (hd : a.dienst.informatiemaatschappij = true) (hv : g.verplicht a.verlener = true) (hg : g ∉ a.getoond) : art3_15d_voldaan a = false := by
  have hall : g ∈ Dienstgegeven.alle := by cases g <;> decide
  have : Dienstgegeven.alle.all (fun g => !g.verplicht a.verlener || a.getoond.contains g) = false := by
    rw [List.all_eq_false]
    exact ⟨g, hall, by simp [hv, hg]⟩
  rw [art3_15d_voldaan, hd, this]; rfl

/-- **Een adres is ook voor een webwinkel zonder kantoor verplicht**: wat hij verder ook toont, zonder adres voldoet hij niet. -/
theorem art3_15d_adresVerplicht (a : Dienstaanbod) (hd : a.dienst.informatiemaatschappij = true) (hg : .adresVanVestiging ∉ a.getoond) : art3_15d_voldaan a = false :=
  art3_15d_ietsWeg a .adresVanVestiging hd rfl hg

/-- Een webwinkel: een dienst van de informatiemaatschappij. -/
def voorbeeldWebwinkel : Dienst := ⟨true, true, true, true⟩

/-- **Alles behalve het adres is niet genoeg, en alles behalve de naam ook niet.** Een advocaat met een webdienst noemt zijn orde, zijn titel én de beroepsregels. Een winkel in de straat valt niet onder dit artikel. -/
theorem art3_15d_zonderAdres : let advocaat : Dienstverlener := { gereglementeerdBeroep := true, ingeschrevenBijBeroepsorganisatie := true }; let met := fun v weg => art3_15d_voldaan { dienst := voorbeeldWebwinkel, verlener := v, getoond := Dienstgegeven.alle.filter (· != weg) }
    met {} .adresVanVestiging = false ∧ met {} .identiteit = false ∧ met {} .beroepsregels = true ∧ met advocaat .beroepsvereniging = false ∧ met advocaat .beroepstitelEnStaat = false ∧ met advocaat .beroepsregels = false ∧
    met advocaat .btwNummer = true ∧ art3_15d_voldaan { dienst := { voorbeeldWebwinkel with geheelElektronisch := false }, getoond := [] } = true := by decide

/-- **Wie een gereglementeerd beroep heeft maar nergens lid is, hoeft geen beroepsvereniging te noemen**, wel zijn titel en de beroepsregels. Wie lid is van een vereniging zonder zo'n beroep te hebben, hoeft niets van dit alles te noemen. -/
theorem art3_15d_nietIngeschreven : let v : Dienstverlener := { gereglementeerdBeroep := true }; let lid : Dienstverlener := { ingeschrevenBijBeroepsorganisatie := true }
    Dienstgegeven.beroepsvereniging.verplicht v = false ∧ Dienstgegeven.beroepstitelEnStaat.verplicht v = true ∧ Dienstgegeven.beroepsregels.verplicht v = true ∧
    Dienstgegeven.beroepsvereniging.verplicht { v with ingeschrevenBijBeroepsorganisatie := true } = true ∧ [Dienstgegeven.beroepsvereniging, .beroepstitelEnStaat, .beroepsregels].any (·.verplicht lid) = false := by decide

/-- **"€ 20" zonder te zeggen of de verzendkosten erbij zitten, mag niet.** Welke kosten dat zijn, hoeft er alleen bij als dat kan. -/
theorem art3_15d_lid2_verzendkosten : let met := fun p => art3_15d_voldaan { dienst := voorbeeldWebwinkel, getoond := Dienstgegeven.alle, prijzen := [{}, p] }
    met {} = true ∧ met { vermeldtOfLeveringskosten := false } = false ∧ met { vermeldtOfBelasting := false } = false ∧ met { duidelijkEnOndubbelzinnig := false } = false ∧
    met { vermeldtWelke := false } = false ∧ met { vermeldtWelke := false, welkeIsMogelijk := false } = true := by decide

vereist WetOpDeOmzetbelasting1968 art "2a" lid 1 voor Dienstverlener omdat "art. 3:15d lid 1 onder f: het btw-identificatienummer"

/-- Art. 3:15e lid 3: commerciële communicatie prijst goederen, diensten of het imago aan van wie een activiteit of gereglementeerd beroep uitoefent. Een domeinnaam of e-mailadres is het niet, en een onafhankelijke
mededeling, vooral zonder betaling, ook niet. -/
@[artikel "3:15e" 3]
def art3_15e_commercieel (prijstAan alleenToegangsinformatie onafhankelijkOpgesteld : Bool) : Bool := prijstAan && !alleenToegangsinformatie && !onafhankelijkOpgesteld

/-- Een uiting die misschien commerciële communicatie is (art. 3:15e). Lid 2 is vervallen. -/
@[artikel "3:15e" 1, artikel "3:15e" 3]
structure Reclame where
  /-- De dienst waarvan de uiting deel uitmaakt of die zij zelf vormt; `none`: geen dienst, zoals een poster. -/
  bijDienst : Option Dienst
  /-- Lid 3: zij prijst aan, geeft alleen toegang (domeinnaam, e-mailadres), of is onafhankelijk opgesteld. -/
  prijstAan : Bool := true
  alleenToegangsinformatie : Bool := false
  onafhankelijkOpgesteld : Bool := false
  /-- a -/
  herkenbaar : Bool
  /-- b -/
  noemtOpdrachtgever : Bool
  /-- c: een aanbieding, wedstrijd of spel, en of de aard en voorwaarden duidelijk zijn. -/
  aanbiedingOfSpel : Bool := false
  voorwaardenDuidelijk : Bool := false
  /-- d: ongevraagde e-mail, en of die al bij ontvangst herkenbaar is. -/
  ongevraagdeMail : Bool := false
  herkenbaarBijOntvangst : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:15e lid 1: geldt het voor deze uiting? Alleen voor commerciële communicatie (lid 3) die deel is van een dienst van de informatiemaatschappij of er zelf een is. -/
@[artikel "3:15e" 1, artikel "3:15e" 3]
def Reclame.valtOnder15e (r : Reclame) : Bool := art3_15e_commercieel r.prijstAan r.alleenToegangsinformatie r.onafhankelijkOpgesteld && r.bijDienst.any (·.informatiemaatschappij)

/-- Art. 3:15e lid 1: voldoet de opdrachtgever? -/
@[artikel "3:15e" 1]
def art3_15e_voldaan (r : Reclame) : Bool := !r.valtOnder15e ||
  (r.herkenbaar && r.noemtOpdrachtgever && (!r.aanbiedingOfSpel || r.voorwaardenDuidelijk) && (!r.ongevraagdeMail || r.herkenbaarBijOntvangst))

/-- **Een anonieme banner op een website mag niet, een anonieme poster in de straat raakt dit artikel niet.** Een onafhankelijke recensie en een losse domeinnaam ook niet. Een prijsvraag zonder voorwaarden en spam die pas na openen reclame blijkt, mogen niet. -/
theorem art3_15e_bannerEnPoster : let banner : Reclame := { bijDienst := some voorbeeldWebwinkel, herkenbaar := true, noemtOpdrachtgever := false }; let net : Reclame := { banner with noemtOpdrachtgever := true }
    art3_15e_voldaan banner = false ∧ art3_15e_voldaan { banner with bijDienst := none } = true ∧ art3_15e_voldaan { banner with bijDienst := some { voorbeeldWebwinkel with opIndividueelVerzoek := false } } = true ∧
    art3_15e_voldaan { banner with onafhankelijkOpgesteld := true } = true ∧ art3_15e_voldaan { banner with alleenToegangsinformatie := true } = true ∧ art3_15e_voldaan net = true ∧
    art3_15e_voldaan { net with herkenbaar := false } = false ∧ art3_15e_voldaan { net with aanbiedingOfSpel := true } = false ∧ art3_15e_voldaan { net with ongevraagdeMail := true } = false := by decide

/-- Waarmee iemand bij de aangewezen rechtspersoon komt (art. 3:15f lid 1). -/
@[artikel "3:15f" 1]
inductive Informatiepunt where
  /-- a: algemene informatie over contractuele rechten en plichten, klachtenprocedures en rechtsmiddelen bij een geschil. -/
  | rechtenKlachtenEnRechtsmiddelen
  /-- b: gegevens over autoriteiten en organisaties die verder kunnen helpen. -/
  | waarHulpTeVinden
  /-- Iets anders, zoals bijstand in een lopend geschil. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:15f lid 1: kan iemand zich met deze vraag tot de rechtspersoon richten? Dat kunnen wie een dienst van de informatiemaatschappij verleent en wie haar gebruikt, zodra de minister een rechtspersoon heeft aangewezen. -/
@[artikel "3:15f" 1]
def Informatiepunt.magGesteld (v : Informatiepunt) (d : Dienst) (verleent gebruikt rechtspersoonAangewezen : Bool) : Bool :=
  d.informatiemaatschappij && (verleent || gebruikt) && rechtspersoonAangewezen && v != .anders

/-- **Niet alleen de klant, ook de webwinkel zelf kan met vragen terecht**, maar niet voor bijstand in een zaak, en niet als er niemand is aangewezen. -/
theorem art3_15f_ookWebwinkel : Informatiepunt.rechtenKlachtenEnRechtsmiddelen.magGesteld voorbeeldWebwinkel true false true = true ∧ Informatiepunt.waarHulpTeVinden.magGesteld voorbeeldWebwinkel false true true = true ∧
    Informatiepunt.waarHulpTeVinden.magGesteld voorbeeldWebwinkel false false true = false ∧ Informatiepunt.anders.magGesteld voorbeeldWebwinkel false true true = false ∧
    Informatiepunt.waarHulpTeVinden.magGesteld voorbeeldWebwinkel false true false = false := by decide

/-- Waar een overeenkomstige organisatie zit (art. 3:15f lid 2). -/
@[artikel "3:15f" 2]
inductive Organisatiestaat where
  | andereEuLidstaat
  /-- Partij bij de EER-overeenkomst en geen lidstaat: Noorwegen, IJsland en Liechtenstein. -/
  | overigeEerStaat
  | buitenEer
  deriving DecidableEq, Repr

/-- Art. 3:15f lid 2: moet de rechtspersoon met de organisatie in die staat samenwerken? -/
@[artikel "3:15f" 2]
def Organisatiestaat.samenwerken (s : Organisatiestaat) (overeenkomstigeOrganisatie : Bool) : Bool := overeenkomstigeOrganisatie && s != .buitenEer

/-- **Met de zusterorganisatie in Noorwegen wel, met die in Zwitserland niet**: de EER beslist, niet alleen de EU. -/
theorem art3_15f_noorwegen : Organisatiestaat.overigeEerStaat.samenwerken true = true ∧ Organisatiestaat.andereEuLidstaat.samenwerken true = true ∧ Organisatiestaat.buitenEer.samenwerken true = false ∧
    Organisatiestaat.andereEuLidstaat.samenwerken false = false := by decide

/-- Art. 3:15f lid 3: is er een overtreding die de controleurs van de FIOD-ECD opsporen? Dat is overtreding van art. 3:15d of van art. 3:15e lid 1. De straf staat in de Wet op de economische delicten. -/
@[artikel "3:15f" 3]
def art3_15f_opsporing (a : Dienstaanbod) (reclames : List Reclame) : Bool := !art3_15d_voldaan a || reclames.any (!art3_15e_voldaan ·)

/-- **Eén anonieme banner is genoeg voor opsporing, ook als de website zelf in orde is**, en omgekeerd. Een anonieme poster naast zo'n site telt niet. -/
theorem art3_15f_banner : let site : Dienstaanbod := { dienst := voorbeeldWebwinkel, getoond := Dienstgegeven.alle }; let banner : Reclame := { bijDienst := some voorbeeldWebwinkel, herkenbaar := true, noemtOpdrachtgever := false }
    art3_15f_opsporing site [] = false ∧ art3_15f_opsporing site [banner] = true ∧ art3_15f_opsporing { site with getoond := [] } [] = true ∧ art3_15f_opsporing site [{ banner with bijDienst := none }] = false := by decide

/-- **Buiten een dienst van de informatiemaatschappij valt er niets op te sporen**, wat er ook ontbreekt: niet bij een andere dienst, en niet bij reclame die geen deel is van zo'n dienst. -/
theorem art3_15f_buitenDienst (a : Dienstaanbod) (reclames : List Reclame) (ha : a.dienst.informatiemaatschappij = false) (hr : ∀ r ∈ reclames, r.bijDienst.any (·.informatiemaatschappij) = false) : art3_15f_opsporing a reclames = false := by
  have h : reclames.any (!art3_15e_voldaan ·) = false := by
    rw [List.any_eq_false]
    intro r hm
    simp [art3_15e_voldaan, Reclame.valtOnder15e, hr r hm]
  rw [art3_15f_opsporing, h, art3_15d_voldaan, ha]; rfl

/-! ## Administratie (art. 3:15i en 3:15j) -/

/-- Een stuk uit de administratie van een ondernemer (art. 3:15i lid 2 met art. 2:10 lid 3 en 4). -/
@[artikel "3:15i" 2]
structure Bewaarstuk where
  soort : Administratiestuk := .administratie
  /-- De dag waarop de zeven jaren zijn verstreken. -/
  eindeTermijn : Dag
  origineelBewaard : Bool := true
  /-- Overgebracht op een andere gegevensdrager. -/
  overgebracht : Bool := false
  /-- Art. 2:10 lid 4: juist en volledig weergegeven, de volledige bewaartijd beschikbaar, en binnen redelijke tijd leesbaar te maken. -/
  juistVolledig : Bool := false
  volledigBeschikbaar : Bool := false
  leesbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:15i lid 2 met art. 2:10 lid 3 en 4: is voor dit stuk op dag `t` aan de bewaarplicht voldaan? Een omzetting vervangt het origineel als art. 2:10 lid 4 haar toelaat. -/
@[artikel "3:15i" 2]
def Bewaarstuk.inOrde (s : Bewaarstuk) (t : Dag) : Bool := art2_10_bewaringNageleefd .bedrijfOfBeroep s.soort.bewaarplichtig
  (s.origineelBewaard || (s.overgebracht && art2_10_lid4_magOverbrengen (s.soort == .balansOfStaat) s.juistVolledig s.volledigBeschikbaar s.leesbaar)) s.eindeTermijn t

/-- De administratie van iemand op een bepaald moment (art. 3:15i). -/
@[artikel "3:15i" 1, artikel "3:15i" 2]
structure Ondernemersadministratie where
  /-- Lid 1: hij oefent een bedrijf of zelfstandig een beroep uit. -/
  bedrijfOfZelfstandigBeroep : Bool := true
  /-- Lid 1: "naar de eisen van dat bedrijf of beroep" (oordeel). -/
  naarEisenVanBedrijf : Bool := true
  /-- Lid 1: zo gevoerd dat zijn rechten en verplichtingen te allen tijde kunnen worden gekend. -/
  kenbaarUitAdministratie : Bool := true
  /-- Lid 1: ook zo bewaard. -/
  kenbaarUitBewaardeStukken : Bool := true
  /-- Lid 2: de laatste dag van het afgelopen boekjaar, en de dag waarop balans en staat van baten en lasten op papier stonden. -/
  eindeBoekjaar : Dag
  balansEnStaatOpPapier : Option Dag := none
  stukken : List Bewaarstuk := []
  deriving DecidableEq, Repr

/-- Art. 3:15i lid 1 en 2: is de plicht op dag `t` nageleefd? Voeren en bewaren zijn twee eisen (lid 1, zoals art. 2:10 lid 1). Lid 2 verklaart art. 2:10 lid 2–4 van overeenkomstige toepassing: de balans en staat binnen zes maanden na het boekjaar, zeven
jaar bewaren, en overbrengen op een andere gegevensdrager. Zolang de zes maanden lopen, hoeft de balans er nog niet te zijn. -/
@[artikel "3:15i" 1, artikel "3:15i" 2]
def art3_15i_nageleefd (a : Ondernemersadministratie) (t : Dag) : Bool := !a.bedrijfOfZelfstandigBeroep ||
  (art2_10_administratieNageleefd a.naarEisenVanBedrijf a.kenbaarUitAdministratie a.kenbaarUitBewaardeStukken &&
    (decide (t ≤ maandenNaAfloop a.eindeBoekjaar 6) || art2_10_lid2_opTijd a.eindeBoekjaar a.balansEnStaatOpPapier) && a.stukken.all (·.inOrde t))

/-- **De schoenendoos met bonnetjes is niet genoeg**: de administratie moet passen bij het bedrijf, goed zijn gevoerd én goed zijn bewaard. Wie geen bedrijf of zelfstandig beroep heeft, hoeft niets. -/
theorem art3_15i_schoenendoos (e t : Dag) (h : t ≤ maandenNaAfloop e 6) : art3_15i_nageleefd { eindeBoekjaar := e } t = true ∧ art3_15i_nageleefd { eindeBoekjaar := e, naarEisenVanBedrijf := false } t = false ∧
    art3_15i_nageleefd { eindeBoekjaar := e, kenbaarUitAdministratie := false } t = false ∧ art3_15i_nageleefd { eindeBoekjaar := e, kenbaarUitBewaardeStukken := false } t = false ∧
    ∀ a : Ondernemersadministratie, a.bedrijfOfZelfstandigBeroep = false → art3_15i_nageleefd a t = true := by
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩ <;> simp_all [art3_15i_nageleefd, art2_10_administratieNageleefd]

/-- **Over 2025 moet ook een eenmanszaak uiterlijk op 30 juni 2026 een balans hebben**; op 1 juli is het te laat. -/
theorem art3_15i_balans : let a : Ondernemersadministratie := { eindeBoekjaar := Datum.nr ⟨2025, 12, 31⟩ }
    art3_15i_nageleefd a (Datum.nr ⟨2026, 6, 30⟩) = true ∧ art3_15i_nageleefd a (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art3_15i_nageleefd { a with balansEnStaatOpPapier := some (Datum.nr ⟨2026, 6, 30⟩) } (Datum.nr ⟨2026, 7, 1⟩) = true ∧
    art3_15i_nageleefd { a with balansEnStaatOpPapier := some (Datum.nr ⟨2026, 7, 1⟩) } (Datum.nr ⟨2026, 7, 2⟩) = false := by decide +kernel

/-- **Facturen inscannen en weggooien mag, de papieren balans weggooien niet.** Een onvolledige of onleesbare scan telt niet, en na zeven jaar mag alles weg. -/
theorem art3_15i_scannen (e : Dag) (h : 0 < e) : let scan : Bewaarstuk := { eindeTermijn := e, origineelBewaard := false, overgebracht := true, juistVolledig := true, volledigBeschikbaar := true, leesbaar := true }
    scan.inOrde 0 = true ∧ { scan with soort := .balansOfStaat }.inOrde 0 = false ∧ { scan with juistVolledig := false }.inOrde 0 = false ∧ { scan with volledigBeschikbaar := false }.inOrde 0 = false ∧
    { scan with leesbaar := false }.inOrde 0 = false ∧ { scan with overgebracht := false }.inOrde 0 = false ∧ { scan with overgebracht := false }.inOrde e = true ∧
    art3_15i_nageleefd { eindeBoekjaar := 0, stukken := [{ scan with overgebracht := false }] } 0 = false := by
  simp [Bewaarstuk.inOrde, art3_15i_nageleefd, art2_10_bewaringNageleefd, art2_10_bewaarjaren, art2_10_lid4_magOverbrengen, Administratiestuk.bewaarplichtig, h]

/-- De procedure die een schuldeiser toegang geeft (art. 3:15j onder d). -/
@[artikel "3:15j"]
inductive Insolventieprocedure where
  | faillissement
  /-- De schuldsaneringsregeling natuurlijke personen. -/
  | schuldsanering
  deriving DecidableEq, Repr

/-- Wiens boekhouding het is (art. 3:15j). -/
@[artikel "3:15j"]
inductive Boekhouding where
  | vanErflater
  | overGemeenschap
  | vanVennootschap
  | vanFailliet
  /-- Van degene op wie de schuldsaneringsregeling van toepassing is. -/
  | vanSaniet
  | andere
  deriving DecidableEq, Repr

/-- Wie openlegging kan vorderen (art. 3:15j): iemand met deze hoedanigheid in dezelfde nalatenschap, gemeenschap, vennootschap of procedure als de boekhouding. -/
@[artikel "3:15j"]
inductive Openleggingseiser where
  /-- a -/
  | erfgenaam
  /-- b -/
  | deelgenoot
  /-- c -/
  | vennoot
  /-- d: `none`: er loopt geen faillissement of schuldsanering. -/
  | schuldeiser (procedure : Option Insolventieprocedure)
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:15j: de boekhouding waarvan deze eiser openlegging kan vorderen. -/
@[artikel "3:15j"]
def Openleggingseiser.boekhouding : Openleggingseiser → Option Boekhouding
  | .erfgenaam => some .vanErflater
  | .deelgenoot => some .overGemeenschap
  | .vennoot => some .vanVennootschap
  | .schuldeiser (some .faillissement) => some .vanFailliet
  | .schuldeiser (some .schuldsanering) => some .vanSaniet
  | .schuldeiser none | .ander => none

/-- Art. 3:15j: openlegging, alleen van de genoemde boekhouding en voor zover de eiser daarbij een rechtstreeks en voldoende belang heeft. -/
@[artikel "3:15j"]
def Openleggingseiser.kanVorderen (e : Openleggingseiser) (van : Boekhouding) (rechtstreeksEnVoldoendeBelang : Bool) : Bool := rechtstreeksEnVoldoendeBelang && e.boekhouding == some van

/-- **Een erfgenaam mag in de boeken van de erflater kijken, niet in die van diens vennootschap**; daarvoor moet hij vennoot zijn. Elke eiser heeft hoogstens één boekhouding, en zonder belang geen enkele. -/
theorem art3_15j_eigenBoekhouding (e : Openleggingseiser) (x y : Boekhouding) (hx : e.kanVorderen x true = true) (hy : e.kanVorderen y true = true) : x = y ∧ e.kanVorderen x false = false ∧
    Openleggingseiser.erfgenaam.kanVorderen .vanErflater true = true ∧ Openleggingseiser.erfgenaam.kanVorderen .vanVennootschap true = false ∧ Openleggingseiser.vennoot.kanVorderen .vanVennootschap true = true ∧
    Openleggingseiser.deelgenoot.kanVorderen .overGemeenschap true = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [Openleggingseiser.kanVorderen] at hx hy
  simpa [hx] using hy

/-- **Een schuldeiser krijgt de boeken pas te zien als het te laat is**: bij een slecht betalende schuldenaar die nog niet failliet is of in de schuldsanering zit, geeft dit artikel hem niets. (Art. 194 Rv geeft een eigen weg naar gegevens.) -/
theorem art3_15j_schuldeiser (van : Boekhouding) (b : Bool) : (Openleggingseiser.schuldeiser none).kanVorderen van b = false ∧ (Openleggingseiser.schuldeiser (some .faillissement)).kanVorderen .vanFailliet true = true ∧
    (Openleggingseiser.schuldeiser (some .schuldsanering)).kanVorderen .vanSaniet true = true := ⟨by cases b <;> rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
