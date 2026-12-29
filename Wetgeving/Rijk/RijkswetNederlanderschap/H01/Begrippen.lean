import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.WetVaststellingsprocedureStaatloosheid.H01.Vaststelling

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 1: begrippen

Bron: BWBR0003738, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0003738/2026-10-01>

Gebeurtenissen zijn een `Dag`, geboortes een `Datum`. Of iemand op een dag Nederlander is, volgt uit een `Bezit`:
de perioden waarin hij het Nederlanderschap had. Zo is na te rekenen wat terugwerkende kracht doet.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-! ## Plaatsen -/

/-- De gebieden die de wet onderscheidt. -/
inductive Plaats where
  | europeesNederland
  /-- Bonaire, Sint Eustatius of Saba. -/
  | openbaarLichaam
  | aruba | curacao | sintMaarten
  /-- Buiten het Koninkrijk, waar het Verdrag betreffende de Europese Unie geldt. -/
  | europeseUnie
  | elders
  deriving DecidableEq, Repr

/-- "Nederland": het Europese deel en de openbare lichamen. -/
def Plaats.nederland : Plaats → Bool
  | .europeesNederland | .openbaarLichaam => true
  | _ => false

/-- "Nederland, Aruba, Curaçao of Sint Maarten" (art. 3, 4, 5, 15), en ook de langere opsomming met "het Europese deel
van Nederland" en de openbare lichamen (art. 6, 8, 11). -/
def Plaats.koninkrijk : Plaats → Bool
  | .aruba | .curacao | .sintMaarten => true
  | p => p.nederland

/-! ## Tijd -/

/-- Zijn er op dag `op` minstens `n` jaren verstreken sinds dag `sinds`? Zonder begindag niet. -/
def jarenVol (sinds : Option Dag) (n : Nat) (op : Dag) : Bool :=
  sinds.any fun s => decide (Kalender.jarenLater s n ≤ op)

/-- Is iemand op dag `op` minstens `n` jaar oud? -/
def oud (geboren : Datum) (n : Nat) (op : Dag) : Bool := geboren.leeftijdBereikt (Kalender.datumVan op) n

/-- De inwerkingtreding van de Rijkswet. -/
def inwerkingtreding : Dag := Datum.nr ⟨1985, 1, 1⟩

/-- De inwerkingtreding van de Rijkswet van 21 december 2000, Stb. 618. -/
def inwerkingtreding2003 : Dag := Datum.nr ⟨2003, 4, 1⟩

/-! ## Art. 1 -/

/-- Een huwelijk of een geregistreerd partnerschap, met de dag waarop het is gesloten. -/
structure Verbintenis where
  sinds : Dag
  /-- Een partnerschap: in Nederland geregistreerd, of elders en erkend volgens art. 10:61 en 10:62 BW. -/
  partnerschap : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 lid 2: een geregistreerd partnerschap geldt als huwelijk, behalve voor art. 15A onder a. -/
@[artikel "1" 2]
def art1_lid2_huwelijk (v : Verbintenis) (voorArt15Aa : Bool := false) : Bool := !v.partnerschap || !voorArt15Aa

vereist BurgerlijkWetboek art "10:61" voor art1_lid2_huwelijk omdat "erkenning van een buitenlands partnerschap"
vereist BurgerlijkWetboek art "10:62" voor art1_lid2_huwelijk omdat "erkenning van een buitenlands partnerschap"

/-- Art. 1 lid 1 onder b: meerderjarig is wie achttien is of "voordien in het huwelijk is getreden". Ook na een
scheiding blijft dat zo. -/
@[artikel "1" 1]
def art1_lid1_b_meerderjarig (geboren : Datum) (verbintenis : Option Verbintenis) (op : Dag)
    (voorArt15Aa : Bool := false) : Bool :=
  oud geboren 18 op || verbintenis.any fun v => decide (v.sinds ≤ op) && art1_lid2_huwelijk v voorArt15Aa

/-- Wie getrouwd is op zijn zeventiende, is voor deze wet meerderjarig en voor art. 1:233 BW minderjarig. -/
theorem art1_lid1_b_afwijkingBW :
    let geboren : Datum := ⟨2007, 1, 1⟩
    art1_lid1_b_meerderjarig geboren (some { sinds := Datum.nr ⟨2024, 1, 10⟩ }) (Datum.nr ⟨2024, 2, 9⟩) = true ∧
      BurgerlijkWetboek.art1_233_minderjarig geboren ⟨2024, 2, 9⟩ = true := by decide +kernel

/-- Wie achttien is, is meerderjarig, getrouwd of niet. -/
theorem art1_lid1_b_achttien (g : Datum) (v : Option Verbintenis) (op : Dag) (b : Bool) (h : oud g 18 op = true) :
    art1_lid1_b_meerderjarig g v op b = true := by simp [art1_lid1_b_meerderjarig, h]

/-- Art. 1 lid 1 onder e: vreemdeling is wie de Nederlandse nationaliteit niet bezit. -/
@[artikel "1" 1]
def art1_lid1_e_vreemdeling (s : Vreemdelingenwet2000.Status) : Bool := s != .nederlander

/-- Het begrip is ruimer dan in de Vreemdelingenwet 2000: die zondert uit wie als Nederlander wordt behandeld. -/
theorem art1_lid1_e_ruimerDanVw :
    (∀ s, Vreemdelingenwet2000.art1_vreemdeling s = true → art1_lid1_e_vreemdeling s = true) ∧
      art1_lid1_e_vreemdeling .alsNederlanderBehandeld = true ∧
      Vreemdelingenwet2000.art1_vreemdeling .alsNederlanderBehandeld = false :=
  ⟨by intro s; cases s <;> simp [Vreemdelingenwet2000.art1_vreemdeling, art1_lid1_e_vreemdeling], rfl, rfl⟩

/-- Art. 1 lid 1 onder f: staatloze. In Europees Nederland beslist de vaststelling volgens de Wet
vaststellingsprocedure staatloosheid, in de rest van het Koninkrijk of enige staat iemand als onderdaan beschouwt. -/
@[artikel "1" 1]
def art1_lid1_f_staatloos (toepassingIn : Plaats) (onderdaanVanEnigeStaat : Bool)
    (vaststelling : Option WetVaststellingsprocedureStaatloosheid.Vaststelling) : Bool :=
  if toepassingIn = .europeesNederland then
    WetVaststellingsprocedureStaatloosheid.art4_5_staatloos vaststelling onderdaanVanEnigeStaat
  else !onderdaanVanEnigeStaat

/-- Wie nergens onderdaan is maar geen vaststelling heeft, is staatloos op Bonaire en niet in Europees Nederland. -/
theorem art1_lid1_f_verschil :
    art1_lid1_f_staatloos .openbaarLichaam false none = true ∧
      art1_lid1_f_staatloos .europeesNederland false none = false := by decide

/-! ## Bezit van het Nederlanderschap -/

/-- Nederlander van `vanaf` tot (niet tot en met) `tot`. -/
structure Periode where
  vanaf : Dag
  tot : Option Dag := none
  deriving DecidableEq, Repr

def Periode.op (p : Periode) (d : Dag) : Bool := decide (p.vanaf ≤ d) && p.tot.all fun t => decide (d < t)

/-- De perioden waarin iemand Nederlander was. -/
abbrev Bezit := List Periode

/-- Was iemand op dag `d` Nederlander? -/
def Bezit.op (b : Bezit) (d : Dag) : Bool := b.any (Periode.op · d)

/-- Verlies op dag `d`, zonder terugwerkende kracht: elke periode eindigt uiterlijk dan. -/
def Bezit.verlies (b : Bezit) (d : Dag) : Bezit :=
  b.map fun p => { p with tot := some (match p.tot with | none => d | some t => min t d) }

/-- Intrekking die terugwerkt tot de verkrijging op dag `verkregen`: die periode is er nooit geweest. -/
def Bezit.vervalt (b : Bezit) (verkregen : Dag) : Bezit := b.filter (·.vanaf != verkregen)

/-- Art. 2 lid 1: verlies verandert niets aan de dagen ervoor. -/
@[artikel "2" 1]
theorem art2_lid1_geenTerugwerking (b : Bezit) (d x : Dag) (h : x < d) : (b.verlies d).op x = b.op x := by
  unfold Bezit.verlies Bezit.op
  rw [List.any_map]
  congr 1
  funext p
  obtain ⟨v, t⟩ := p
  cases t with
  | none => simp [Periode.op, h]
  | some t => simp [Periode.op, Nat.lt_min, h]

/-- Art. 2 lid 1, "tenzij de wet anders bepaalt": de bepalingen met terugwerkende kracht. -/
@[artikel "2" 1]
inductive Terugwerkend where
  /-- Art. 6 lid 1 onder p en lid 8: tot de dag waarop het Nederlanderschap verloren ging. -/
  | herkrijgingUnierecht
  /-- Art. 14 lid 1: tot de dag van verkrijging of verlening. -/
  | intrekkingBedrog
  /-- Art. 28 lid 1: tot de dag waarop het huwelijk is ontbonden. -/
  | gehuwdeVrouw
  deriving DecidableEq, Repr

/-- Een ouder: wanneer hij Nederlander was en wanneer hij is overleden. -/
structure Ouder where
  bezit : Bezit := []
  overleden : Option Dag := none
  deriving DecidableEq, Repr

/-- Nederlander op dag `d`, of als hij toen al was overleden, op de dag van overlijden. -/
def Ouder.nederlander (o : Ouder) (d : Dag) : Bool :=
  o.bezit.op (match o.overleden with | none => d | some x => min x d)

/-- Nederlander op dag `d` en toen nog in leven. -/
def Ouder.levendNederlander (o : Ouder) (d : Dag) : Bool := o.bezit.op d && o.overleden.all fun x => decide (d ≤ x)

/-! ## Art. 2: verklaringen en verzoeken -/

/-- Art. 2 lid 4, eerste zin: het kind mag vanaf twaalf jaar zijn zienswijze geven. -/
@[artikel "2" 4]
def art2_lid4_zienswijze (geboren : Datum) (op : Dag) (verzoektErom : Bool) : Bool := oud geboren 12 op && verzoektErom

/-- Art. 2 lid 4, derde zin: het kind deelt niet als het zestien is en bedenkingen heeft, of als het samen met zijn
vertegenwoordiger of de andere ouder bedenkingen heeft. -/
@[artikel "2" 4]
def art2_lid4_deeltNiet (geboren : Datum) (op : Dag) (bedenkingKind bedenkingOuder : Bool) : Bool :=
  bedenkingKind && (oud geboren 16 op || bedenkingOuder)

/-- Bedenkingen van alleen een ouder houden de verkrijging niet tegen. -/
theorem art2_lid4_alleenOuder (g : Datum) (d : Dag) (b : Bool) : art2_lid4_deeltNiet g d false b = false := by
  simp [art2_lid4_deeltNiet]

/-- Art. 2 lid 3 en 5: wie een verklaring aflegt. -/
@[artikel "2" 3, artikel "2" 5]
def art2_zelfstandig (geboren : Datum) (verbintenis : Option Verbintenis) (op : Dag) (verbondenheid : Bool) : Bool :=
  art1_lid1_b_meerderjarig geboren verbintenis op || (verbondenheid && oud geboren 16 op)

/-! ## Gedeeld door de optie en de naturalisatie -/

/-- De gronden waarop het Nederlanderschap verloren gaat (hoofdstuk 5). -/
@[artikel "14" 7]
inductive Verliesgrond where
  | art14_lid1 | art14_lid2 | art14_lid3 | art14_lid4 | art14_lid6
  | art15_lid1_a | art15_lid1_b | art15_lid1_c | art15_lid1_d | art15_lid1_e
  | art15A_a | art15A_b
  | art16_lid1_a | art16_lid1_b | art16_lid1_c | art16_lid1_d | art16_lid1_e
  | art16A
  deriving DecidableEq, Repr

/-- Verlies van rechtswege: niet door een intrekkingsbesluit en niet door een verklaring van afstand. -/
def Verliesgrond.vanRechtswege : Verliesgrond → Bool
  | .art14_lid1 | .art14_lid2 | .art14_lid3 | .art14_lid4 | .art15_lid1_b | .art15_lid1_d | .art15_lid1_e
  | .art16_lid1_b => false
  | _ => true

/-- Art. 14 lid 5, eerste zin: na intrekking volgens lid 2, 3 of 4 (veroordeling, vreemde krijgsdienst, aansluiting bij een
organisatie op de lijst) is herkrijging uitgesloten. -/
@[artikel "14" 5]
def art14_lid5_uitgesloten (verloren : Option Verliesgrond) : Bool :=
  verloren == some .art14_lid2 || verloren == some .art14_lid3 || verloren == some .art14_lid4

/-- De eis om de andere nationaliteit op te geven, met de uitzonderingen. -/
@[artikel "6a" 2, artikel "9" 3]
structure Afstandseis where
  andereNationaliteit : Bool := false
  /-- Heeft het mogelijke gedaan om haar te verliezen en is bereid dat verder te doen. -/
  doetHetMogelijke : Bool := false
  /-- Open norm. -/
  redelijkerwijsNietTeVerlangen : Bool := false
  /-- Onder a: onderdaan van een staat die partij is bij het Tweede Protocol van 1993. -/
  onderdaanProtocolstaat : Bool := false
  /-- Onder b: in het Koninkrijk geboren en daar nu met hoofdverblijf. -/
  geborenEnWoonachtig : Bool := false
  /-- Onder c; een geregistreerd partnerschap telt mee (art. 1 lid 2). -/
  gehuwdMetNederlander : Bool := false
  /-- Onder d. -/
  erkendVluchteling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6a lid 2 en 9 lid 3: dezelfde vier groepen hoeven geen afstand te doen. -/
@[artikel "6a" 2, artikel "9" 3]
def Afstandseis.vrijgesteld (a : Afstandseis) : Bool :=
  a.onderdaanProtocolstaat || a.geborenEnWoonachtig || a.gehuwdMetNederlander || a.erkendVluchteling

/-- Art. 6a lid 1 en 9 lid 1 onder b: reden om te weigeren. -/
@[artikel "6a" 1, artikel "9" 1]
def Afstandseis.weigering (a : Afstandseis) : Bool :=
  a.andereNationaliteit && !a.doetHetMogelijke && !a.redelijkerwijsNietTeVerlangen && !a.vrijgesteld

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Vanaf twaalf mag een kind meepraten, vanaf zestien telt zijn bezwaar.** Op de verjaardag zelf begint het, en alleen als het kind erom vraagt. -/
theorem art2_lid4_leeftijden : [(⟨2026, 5, 31⟩ : Datum), ⟨2026, 6, 1⟩].map (fun d => art2_lid4_zienswijze ⟨2014, 6, 1⟩ d.nr true) = [false, true] ∧ art2_lid4_zienswijze ⟨2014, 6, 1⟩ (Datum.nr ⟨2026, 6, 1⟩) false = false ∧
    [(⟨2026, 5, 31⟩ : Datum), ⟨2026, 6, 1⟩].map (fun d => art2_lid4_deeltNiet ⟨2010, 6, 1⟩ d.nr true false) = [false, true] := by decide +kernel

/-- **Beloven kan een zestienjarige zelf, vragen nog niet.** De verklaring van verbondenheid legt hij zelfstandig af; een verzoek of optieverklaring doet zijn vertegenwoordiger, tenzij hij getrouwd is. -/
theorem art2_zestien : let d := Datum.nr ⟨2026, 6, 1⟩
    art2_zelfstandig ⟨2010, 6, 1⟩ none d true = true ∧ art2_zelfstandig ⟨2010, 6, 2⟩ none d true = false ∧ art2_zelfstandig ⟨2010, 6, 1⟩ none d false = false ∧
      art2_zelfstandig ⟨2010, 6, 1⟩ (some { sinds := Datum.nr ⟨2026, 1, 1⟩ }) d false = true ∧ art2_zelfstandig ⟨2008, 6, 1⟩ none d false = true := by decide +kernel

/-- Getrouwd zijn maakt meerderjarig vanaf de dag van het huwelijk, en een partnerschap ook, behalve voor art. 15A onder a. -/
theorem art1_lid1_b_partnerschap (p : Bool) : let g : Datum := ⟨2009, 6, 1⟩
    let v : Verbintenis := { sinds := Datum.nr ⟨2026, 6, 1⟩, partnerschap := p }
    art1_lid1_b_meerderjarig g (some v) (Datum.nr ⟨2026, 6, 1⟩) = true ∧ art1_lid1_b_meerderjarig g (some v) (Datum.nr ⟨2026, 5, 31⟩) = false ∧
      art1_lid1_b_meerderjarig g (some v) (Datum.nr ⟨2026, 6, 1⟩) true = !p := by cases p <;> decide +kernel

/-- **Elk van de drie intrekkingen wegens veiligheid sluit de weg terug af**, en geen enkel ander verlies. -/
theorem art14_lid5_alleenVeiligheid (g : Verliesgrond) : art14_lid5_uitgesloten (some g) = true ↔ g = .art14_lid2 ∨ g = .art14_lid3 ∨ g = .art14_lid4 := by cases g <;> decide

/-- **Afstand doen hoeft niet als er één goede reden is.** Wie geen andere nationaliteit heeft, zijn best doet, het redelijkerwijs niet kan, of tot een van de vier groepen van art. 6a lid 2 en 9 lid 3 hoort,
wordt hierop niet geweigerd. -/
theorem afstand_eenReden (a d r p g h v : Bool) : (Afstandseis.mk a d r p g h v).weigering = true ↔ a = true ∧ d = false ∧ r = false ∧ p = false ∧ g = false ∧ h = false ∧ v = false := by
  cases a <;> cases d <;> cases r <;> cases p <;> cases g <;> cases h <;> cases v <;> decide

end Wetgeving.RijkswetNederlanderschap
