import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.OpenbareVoorbereiding
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Goedkeuring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.Waterschapswet.H01.Waterschap

/-!
# Waterschapswet, hoofdstuk II en XXII: opheffen, instellen en reglementeren (art. 2–9 en 164)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 2 en 5: het besluit van provinciale staten -/

/-- Een besluit over een waterschap (art. 2 lid 1). -/
@[artikel "2" 1, artikel "5"]
inductive Waterschapsbesluit where
  | opheffen | instellen
  /-- Vaststelling of wijziging van het reglement; `taakOfGebied`: zij raakt de taak of het gebied. -/
  | reglementVaststellen (taakOfGebied : Bool)
  | reglementWijzigen (taakOfGebied : Bool)
  deriving DecidableEq, Repr

/-- Wie zo'n besluit kan nemen (art. 2, 7 en 9). -/
@[artikel "2" 1, artikel "7" 1, artikel "9" 1]
inductive Regelgever where
  | provincialeStaten | regering | anderen
  deriving DecidableEq, Repr

/-- Art. 2 lid 1, 7 lid 1 en 9 lid 1: is het besluit bevoegd en in de goede vorm genomen? Provinciale staten bij provinciale verordening; de regering bij algemene maatregel van bestuur, en alleen als zij mag voorzien (`regeringMagVoorzien`). -/
@[artikel "2" 1, artikel "7" 1, artikel "9" 1]
def art2_bevoegdGenomen (door : Regelgever) (bijVerordeningOfAmvb regeringMagVoorzien : Bool) : Bool :=
  bijVerordeningOfAmvb && match door with
    | .provincialeStaten => true
    | .regering => regeringMagVoorzien
    | .anderen => false

/-- **Een waterschap kan zijn eigen reglement niet vaststellen**: dat doet de provincie. -/
theorem art2_wie (v m : Bool) : art2_bevoegdGenomen .provincialeStaten v m = v ∧ art2_bevoegdGenomen .regering v m = (v && m) ∧ art2_bevoegdGenomen .anderen v m = false := by cases v <;> cases m <;> decide

/-- Art. 5: moet de Minister van Infrastructuur en Waterstaat het besluit goedkeuren? Niet als het reglement op andere punten dan taak of gebied wijzigt. -/
@[artikel "5"]
def Waterschapsbesluit.goedkeuringNodig : Waterschapsbesluit → Bool
  | .opheffen | .instellen => true
  | .reglementVaststellen t | .reglementWijzigen t => t

/-- Art. 5 met art. 10:25 Awb: kan het besluit in werking treden? -/
@[artikel "5"]
def Waterschapsbesluit.kanWerken (b : Waterschapsbesluit) (goedgekeurd : Bool) : Bool := Awb.art10_25_kanInWerkingTreden b.goedkeuringNodig goedgekeurd

/-- Art. 5: goedkeuring onthouden kan alleen wegens strijd met het recht of het algemeen belang. -/
@[artikel "5"]
def art5_onthouding (strijdMetRecht algemeenBelang : Bool) : Bool := Awb.Onthouding.toegestaan { strijdMetRecht, wettelijkeGrond := algemeenBelang }

/-- Een ander aantal bestuursleden regelt de provincie zelf; een andere grens niet. -/
theorem goedkeuring_alleenTaakEnGebied (g a b : Bool) : (Waterschapsbesluit.reglementWijzigen false).kanWerken false = true ∧ (Waterschapsbesluit.reglementWijzigen true).kanWerken g = g ∧
    (Waterschapsbesluit.reglementVaststellen true).kanWerken g = g ∧ Waterschapsbesluit.instellen.kanWerken g = g ∧ Waterschapsbesluit.opheffen.kanWerken g = g ∧ art5_onthouding a b = (a || b) := by
  cases g <;> cases a <;> cases b <;> decide

/-! ## Art. 3 en 4: de voorbereiding -/

/-- De voorbereiding door gedeputeerde staten (art. 3 en 4). -/
@[artikel "3" 1, artikel "3" 2, artikel "4" 1, artikel "4" 2]
structure Voorbereiding where
  /-- Art. 3 lid 1 en 2 en 4 lid 1: overleg met het dagelijks bestuur van elk betrokken waterschap, ook als een waterschap of de minister het voorstelt. -/
  overleg : Bool
  /-- Art. 4 lid 1: het ontwerp lag ter inzage volgens afdeling 3.4 Awb. -/
  afdeling3_4 : Bool
  /-- Art. 4 lid 2: bij het voorstel zitten het ontwerp, de zienswijzen of een samenvatting, en een standpunt daarover. -/
  ontwerpBijVoorstel : Bool
  zienswijzenBijVoorstel : Bool
  standpuntBijVoorstel : Bool
  deriving DecidableEq, Repr

/-- Art. 3 en 4 lid 1 en 2: is het voorstel aan provinciale staten goed voorbereid? -/
@[artikel "3" 1, artikel "3" 2, artikel "4" 1, artikel "4" 2]
def Voorbereiding.inOrde (v : Voorbereiding) : Bool := v.overleg && v.afdeling3_4 && v.ontwerpBijVoorstel && v.zienswijzenBijVoorstel && v.standpuntBijVoorstel

/-- **Een waterschap wordt niet opgeheven zonder dat zijn dagelijks bestuur is gehoord**, en elke andere eis telt ook. Iedere belanghebbende kan bovendien een zienswijze geven, want afdeling 3.4 Awb geldt. -/
theorem voorbereiding_elkeEis (a b c d e : Bool) : ((Voorbereiding.mk a b c d e).inOrde = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true) ∧
    Awb.art3_15_magZienswijze true false = true := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Art. 4 lid 3: de laatste dag waarop het vastgestelde besluit naar de minister gaat: vier weken. -/
@[artikel "4" 3]
def art4_lid3_uiterlijk (vaststelling : Dag) : Option Dag := AlgemeneTermijnenwet.einddag vaststelling (.weken 4)

/-! ## Art. 5a: waterstaatswerken gaan mee -/

/-- Art. 5a lid 2: de laatste dag voor levering en aanvaarding van de onroerende goederen: twee jaar na de overgang van het beheer, tenzij anders overeengekomen. -/
@[artikel "5a" 1, artikel "5a" 2]
def art5a_leveringUiterlijk (overgangBeheer : Dag) (overeengekomen : Option Dag) : Option Dag := overeengekomen <|> AlgemeneTermijnenwet.einddag overgangBeheer (.jaren 2)

/-- Art. 5a lid 3: de laatste dag om het over de verrekening eens te worden: zes maanden, tenzij anders overeengekomen. -/
@[artikel "5a" 3]
def art5a_verrekeningUiterlijk (overgangBeheer : Dag) (overeengekomen : Option Dag) : Option Dag := overeengekomen <|> AlgemeneTermijnenwet.einddag overgangBeheer (.maanden 6)

/-- Wie het beheer had (art. 5a lid 1). -/
@[artikel "5a" 1]
inductive OudeBeheerder where
  | provincie | gemeente
  /-- Een openbaar lichaam volgens de Wet gemeenschappelijke regelingen. -/
  | openbaarLichaamWgr
  deriving DecidableEq, Repr

/-- Wie bij gebrek aan overeenstemming over de verrekening beslist (art. 5a lid 3). -/
@[artikel "5a" 3]
inductive Verrekenaar where
  | gedeputeerdeStaten | minister
  deriving DecidableEq, Repr

@[inherit_doc Verrekenaar, artikel "5a" 3]
def OudeBeheerder.verrekenaar : OudeBeheerder → Verrekenaar
  | .provincie => .minister
  | .gemeente | .openbaarLichaamWgr => .gedeputeerdeStaten

/-- **De provincie beslist niet over haar eigen rekening**: was zij de oude beheerder, dan beslist de minister. De verrekening moet anderhalf jaar eerder rond zijn dan de levering. -/
theorem art5a_verrekening (b : OudeBeheerder) (d : Dag) : (b.verrekenaar = .minister ↔ b = .provincie) ∧ art5a_leveringUiterlijk (Datum.nr ⟨2026, 1, 1⟩) none = some (Datum.nr ⟨2028, 1, 1⟩) ∧
    art5a_verrekeningUiterlijk (Datum.nr ⟨2026, 1, 1⟩) none = some (Datum.nr ⟨2026, 7, 1⟩) ∧ art5a_leveringUiterlijk d (some 9) = some 9 ∧ art5a_verrekeningUiterlijk d (some 9) = some 9 := by
  refine ⟨by cases b <;> decide, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-! ## Art. 5b: rechtsopvolging bij opheffing -/

/-- Art. 5b lid 1, 2 en 4: welk waterschap op deze dag de rechten, plichten en procedures van het opgeheven waterschap heeft. Van rechtswege op de datum van opheffing; bij de overgang van een deel van het gebied voor dat deel net zo. -/
@[artikel "5b" 1, artikel "5b" 2, artikel "5b" 4]
def art5b_rechthebbende {W : Type} (oud nieuw : W) (opheffing dag : Dag) : W := if opheffing ≤ dag then nieuw else oud

/-- Art. 5b lid 3: kan de overgang van een onroerende zaak aan een latere verkrijger worden tegengeworpen, ook als zij nog niet is ingeschreven? Art. 3:24 lid 1 BW, dat hem anders zou beschermen, "is niet van toepassing". -/
@[artikel "5b" 3]
def art5b_lid3_tegenwerpbaar (f : BurgerlijkWetboek.VerzwegenFeit) (v : BurgerlijkWetboek.Registerverkrijger) : Bool := (fun artikel3_24Geldt => !artikel3_24Geldt || BurgerlijkWetboek.art3_24_tegenwerpbaar f v) false

/-- **Wie een stuk grond koopt van een waterschap dat niet meer bestaat, wordt niet door het register beschermd.** Bij een gewoon feit dat ontbreekt, zou hij dat wel zijn. Een akte is voor de overgang niet nodig. -/
theorem art5b_register (a b : Nat) (d : Dag) : art5b_lid3_tegenwerpbaar .anderInschrijfbaar ⟨true, true, false⟩ = true ∧ BurgerlijkWetboek.art3_24_tegenwerpbaar .anderInschrijfbaar ⟨true, true, false⟩ = false ∧ art5b_rechthebbende a b d d = b ∧
    art5b_rechthebbende a b (d + 1) d = a := by
  refine ⟨rfl, rfl, ite_eq_left (Nat.le_refl d), ite_eq_right (Nat.not_succ_le_self d)⟩

/-! ## Art. 6–9: meer provincies, en de regering -/

/-- Hoe een besluit over een waterschap tot stand komt (art. 2, 6 en 7). -/
@[artikel "2" 1, artikel "6"]
inductive Besluitvorm where
  | eenProvincie
  /-- Art. 6: gemeenschappelijk besluit van de provinciale staten van alle betrokken provincies. -/
  | gemeenschappelijk
  deriving DecidableEq, Repr

/-- Art. 6: ligt het gebied in meer provincies, dan besluiten zij samen. Alleen een reglementswijziging van beperkte strekking kunnen zij bij reglement aan één van hen overlaten. -/
@[artikel "6"]
def Waterschapsbesluit.vorm (b : Waterschapsbesluit) (provincies : Nat) (beperkteStrekking opgedragenAanEen : Bool) : Besluitvorm :=
  if provincies ≤ 1 then .eenProvincie else match b with
    | .reglementWijzigen _ => if beperkteStrekking && opgedragenAanEen then .eenProvincie else .gemeenschappelijk
    | _ => .gemeenschappelijk

/-- **Eén provincie kan een interprovinciaal waterschap niet opheffen**, ook niet als de andere dat goedvindt; kleine reglementswijzigingen kan zij wel doen. -/
theorem vorm_interprovinciaal (b o : Bool) : Waterschapsbesluit.opheffen.vorm 2 b o = .gemeenschappelijk ∧ Waterschapsbesluit.instellen.vorm 2 b o = .gemeenschappelijk ∧ (Waterschapsbesluit.reglementVaststellen b).vorm 2 b o = .gemeenschappelijk ∧
    ((Waterschapsbesluit.reglementWijzigen false).vorm 2 b o = .eenProvincie ↔ b = true ∧ o = true) ∧ Waterschapsbesluit.opheffen.vorm 1 b o = .eenProvincie := by cases b <;> cases o <;> decide

/-- Art. 6, slot: wie art. 3 en 4 dan toepast: een gezamenlijke commissie, tenzij de provincies het aan een van hen opdragen. -/
@[artikel "6"]
def art6_voorbereidingDoorCommissie (opgedragenAanEen : Bool) : Bool := !opgedragenAanEen

/-- Art. 7: kan de regering zelf voorzien omdat provincies het niet eens worden? Als zij niet of niet op tijd overeenstemming hebben, om een verschil over noodzaak of inhoud, en na ontwerp en overleg (lid 2). -/
@[artikel "7" 1, artikel "7" 2]
def art7_regeringMagVoorzien (nietOfNietTijdigEens verschilOverNoodzaakOfInhoud art4Toegepast gsGehoord : Bool) : Bool := nietOfNietTijdigEens && verschilOverNoodzaakOfInhoud && art4Toegepast && gsGehoord

/-- Art. 7 lid 3: art. 4 van de Waterstaatswet 1900 geldt hier niet. -/
@[artikel "7" 3]
def art7_lid3_geldtWaterstaatswet : Bool := false

/-- De weg van uitnodiging naar ingrijpen (art. 8 en 9). -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "9" 1, artikel "9" 2]
structure Uitnodiging where
  /-- Art. 8 lid 1: het belang van een goede organisatie vordert het, en de provincies nemen het besluit niet. -/
  belangVordertHet : Bool
  /-- Art. 8 lid 2: gedeputeerde staten kregen bericht, met de overwegingen; de dag daarvan. -/
  kennisgeving : Dag
  /-- Art. 8 lid 3: de dag van het overleg. -/
  overleg : Dag
  /-- Art. 8 lid 1: de Raad van State is gehoord. -/
  raadVanStateGehoord : Bool
  /-- Art. 8 lid 1 en 9 lid 1: de laatste dag van de gestelde termijn, met verlenging. -/
  termijn : Dag
  /-- Art. 9 lid 2: de minister paste art. 4 toe en hoorde gedeputeerde staten. -/
  voorbereid : Bool
  deriving DecidableEq, Repr

vereist WetOpDeRaadVanState art "27d" voor Uitnodiging omdat "van overeenkomstige toepassing (art. 7 lid 1, 8 lid 1, 9 lid 1 en 164 lid 2)"

/-- Art. 8 lid 3: het overleg is binnen twaalf weken na de kennisgeving. -/
@[artikel "8" 3]
def art8_overlegUiterlijk (kennisgeving : Dag) : Option Dag := AlgemeneTermijnenwet.einddag kennisgeving (.weken 12)

/-- Art. 8: is de uitnodiging goed gedaan? -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3]
def Uitnodiging.inOrde (u : Uitnodiging) : Bool := u.belangVordertHet && u.raadVanStateGehoord && decide (u.kennisgeving ≤ u.overleg) && (art8_overlegUiterlijk u.kennisgeving).any (u.overleg ≤ ·)

/-- Art. 9 lid 1 en 2: mag de regering op deze dag zelf voorzien? Pas als de termijn van de uitnodiging voorbij is zonder gevolg. -/
@[artikel "9" 1, artikel "9" 2]
def Uitnodiging.regeringMagVoorzien (u : Uitnodiging) (gevolgGegeven : Bool) (dag : Dag) : Bool := u.inOrde && u.voorbereid && !gevolgGegeven && decide (u.termijn < dag)

/-- **De regering kan een waterschap niet opheffen zonder de provincie eerst te vragen het zelf te doen.** Elke stap telt, en op de laatste dag van de termijn kan het nog niet. -/
theorem uitnodiging_elkeEis (b r v g : Bool) : let u : Uitnodiging := ⟨b, 1000, 1084, r, 1200, v⟩
    u.regeringMagVoorzien g 1201 = (b && r && v && !g) ∧ (Uitnodiging.mk true 1000 1084 true 1200 true).regeringMagVoorzien false 1200 = false ∧
    (Uitnodiging.mk true 1000 1095 true 1200 true).regeringMagVoorzien false 1201 = false ∧ (Uitnodiging.mk true 1000 999 true 1200 true).regeringMagVoorzien false 1201 = false := by
  cases b <;> cases r <;> cases v <;> cases g <;> decide +kernel

/-- Bij een meningsverschil tussen provincies hoeft er geen uitnodiging te zijn, maar ook daar gaan overleg en ontwerp vooraf. -/
theorem art7_elkeEis (a b c d : Bool) : art7_regeringMagVoorzien a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Art. 9 lid 3: kan de algemene maatregel van bestuur op deze dag in werking zijn? Niet eerder dan acht weken na de plaatsing in het Staatsblad, waarvan de Kamers onverwijld bericht kregen. -/
@[artikel "9" 3]
def art9_lid3_inWerking (plaatsing dag : Dag) (kamersIngelicht : Bool) : Bool := kamersIngelicht && decide (plaatsing + weken 8 ≤ dag)

/-- De Kamers hebben dus acht weken om te reageren. -/
theorem art9_lid3_achtWeken (p : Dag) (k : Bool) : art9_lid3_inWerking p (p + 56) k = k ∧ art9_lid3_inWerking p (p + 55) k = false := by
  cases k <;> simp [art9_lid3_inWerking, weken]

/-- Vaste termijnen: vier weken voor de toezending, twaalf voor het overleg. De Waterstaatswet 1900 speelt bij art. 7 geen rol, en zonder opdracht bereidt een commissie voor. -/
theorem reglement_termijnen : art4_lid3_uiterlijk (Datum.nr ⟨2026, 11, 16⟩) = some (Datum.nr ⟨2026, 12, 14⟩) ∧ art8_overlegUiterlijk (Datum.nr ⟨2026, 9, 7⟩) = some (Datum.nr ⟨2026, 11, 30⟩) ∧ art7_lid3_geldtWaterstaatswet = false ∧
    art6_voorbereidingDoorCommissie false = true ∧ art6_voorbereidingDoorCommissie true = false := by decide +kernel

/-! ## Art. 164: toezicht op interprovinciale waterschappen -/

/-- Art. 164 lid 1: regelt het besluit het toezicht goed? Er moet een regeling zijn, en bij gezamenlijk toezicht ook regels over de voorbereiding. -/
@[artikel "164" 1]
def art164_lid1_inOrde (toezichtGeregeld gemeenschappelijk voorbereidingGeregeld : Bool) : Bool := toezichtGeregeld && (!gemeenschappelijk || voorbereidingGeregeld)

/-- Wie een toezichtsbesluit over een interprovinciaal waterschap neemt (art. 164 lid 2). -/
@[artikel "164" 2]
inductive Toezichtbeslisser where
  | collegesGS | koninklijkBesluit | nogNiemand
  deriving DecidableEq, Repr

/-- Art. 164 lid 2: worden de colleges het niet op tijd eens, dan volgt een koninklijk besluit, op voordracht van de minister na overleg met hen, met de Raad van State gehoord. -/
@[artikel "164" 2]
def art164_lid2_beslisser (eens schriftelijkGemeld overlegMetColleges raadVanStateGehoord : Bool) : Toezichtbeslisser :=
  if eens then .collegesGS else if schriftelijkGemeld && overlegMetColleges && raadVanStateGehoord then .koninklijkBesluit else .nogNiemand

/-- De Kroon hakt de knoop alleen door als de provincies er samen niet uitkomen. -/
theorem art164_elkeEis (e m o r t g v : Bool) : (art164_lid2_beslisser e m o r = .koninklijkBesluit ↔ e = false ∧ m = true ∧ o = true ∧ r = true) ∧ art164_lid1_inOrde t g v = (t && (!g || v)) ∧
    (art164_lid2_beslisser e m o r = .collegesGS ↔ e = true) := by cases e <;> cases m <;> cases o <;> cases r <;> simp [art164_lid2_beslisser, art164_lid1_inOrde]

end Wetgeving.Waterschapswet
