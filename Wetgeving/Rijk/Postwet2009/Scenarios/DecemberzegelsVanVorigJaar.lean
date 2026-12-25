import Basis.Looptijd
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AlgemeneVoorwaarden
import Wetgeving.Rijk.Postbesluit2009.H03.Bezorging
import Wetgeving.Rijk.Postregeling2009.H02.Decemberdrukte
import Wetgeving.Rijk.Postwet2009.H04.Uitvoering

/-!
# Scenario: decemberzegels van vorig jaar

Op eerste kerstdag 2026 vindt iemand een vel decemberzegels van PostNL, met plaatjes van de Efteling. Op de verpakking staat: "Geldig van 10
november 2025 t/m 3 januari 2026." Kunnen deze zegels nog op een kerst- of nieuwjaarskaart? Moet er iets bij? En wanneer komt de
kaart aan?

De verpakking bestaat echt; de kaart is verzonnen. De Postwet zegt niet hoelang een postzegel geldig is. PostNL stelt de
voorwaarden en tarieven vast (art. 24 Postwet) en moet postzegels als betaling aannemen (art. 6 Postbesluit). Het antwoord staat dus in de
voorwaarden van PostNL, en het Burgerlijk Wetboek zegt hoe je die leest als zij elkaar tegenspreken (art. 6:238).

Bronnen van PostNL, alle gelezen op 25 december 2026:
* [Geldigheid](https://www.postnl.nl/klantenservice/decemberzegels/geldigheid/): "Zit er een vervaldatum op decemberzegels? Nee". En over
  oudere zegels met de opdruk "december": "Tijdens de geldigheidsperiode van 9 november 2026 t/m 2 januari 2027 hoef je niet bij te
  plakken."
* Boven aan dezelfde pagina: "Ook die zijn nog geldig. Je moet dan wel bijplakken."
* [Gebruiken](https://www.postnl.nl/klantenservice/decemberzegels/gebruiken/): "Je moet wel bijplakken tot het reguliere posttarief."
* [Bijplakken](https://www.postnl.nl/klantenservice/decemberzegels/frankeren-bijplakken/): een zegel uit 2010 t/m 2025 is € 1,21 waard.
* [Tarieven vanaf 12 juli 2026](https://www.postnl.nl/api/assets/blt43aa441bfc1e29f2/blt5e65605bca8690e0/tarievenboekje-12-juli-2026.pdf)
  en [vanaf januari 2027](https://www.postnl.nl/api/assets/blt43aa441bfc1e29f2/bltbbf1c4a1222d298d/tarievenboekje-januari-2027.pdf).
* [Algemene voorwaarden voor de universele postdienst](https://www.postnl.nl/api/assets/blt43aa441bfc1e29f2/blt47868b1c39e1bdc6/algemene-voorwaarden-universele-postdienst-2024.pdf),
  art. 14.2: genoeg gefrankeerd is een stuk met het verschuldigde bedrag aan "ongebruikte, geldige Postzegels".

Aangenomen:
* op de zegels staat "december" en zij zijn niet gebruikt; op de foto is alleen de achterkant van de verpakking te zien;
* PostNL is dezelfde rechtspersoon als het aangewezen Koninklijke TNT Post BV, onder een nieuwe naam. Dat is niet in het
  Handelsregister nagekeken;
* wat PostNL op haar website over de zegels belooft, hoort bij de overeenkomst;
* de waarde van € 1,21 blijft in 2027 gelijk.
-/

namespace Wetgeving.Postwet2009.Scenarios.DecemberzegelsVanVorigJaar

/-! ## De feiten -/

/-- Eerste kerstdag 2026, een vrijdag. -/
def vandaag : Datum := ⟨2026, 12, 25⟩

/-- De periode op de verpakking. -/
def opDeVerpakking : Looptijd := ⟨⟨2025, 11, 10⟩, some ⟨2026, 1, 3⟩⟩

/-- De decemberperiode van 2026, volgens de website. -/
def decemberperiode : Looptijd := ⟨⟨2026, 11, 9⟩, some ⟨2027, 1, 2⟩⟩

def postNL : Postvervoerbedrijf := art84_bedrijf { naam := "Koninklijke PostNL B.V.", eerdereNamen := ["Koninklijke TNT Post BV"] }

/-- Een kaart van 15 bij 10,5 cm van `gram` gram. -/
def kaart (gram : Nat) : Stuk := { inhoud := .mededelingen, gram := gram, lengte := 150, breedte := 105, dikte := 1 }

/-! ## De voorwaarden van PostNL

Alle bedragen in cent. -/

/-- Het gewone tarief voor een brief binnen Nederland, tot en met 50 gram, in 2026 en 2027. -/
def gewoonTarief (d : Datum) (gram : Nat) : Option Nat :=
  if 50 < gram then none
  else match d.jaar with
    | 2026 => some (if gram ≤ 20 then 140 else 280)
    | 2027 => some (if gram ≤ 20 then 152 else 304)
    | _ => none

/-- De waarde van een decemberzegel uit 2010 tot en met 2025. -/
def zegelwaarde : Nat := 121

/-- De twee uitleggen van wat PostNL over oude decemberzegels zegt. -/
inductive Uitleg where
  /-- In de decemberperiode is één oude zegel genoeg voor een kerst- of nieuwjaarskaart. -/
  | nietBijplakken
  /-- Alleen zegels van dit jaar krijgen het voordeel; oude zegels tellen altijd voor hun waarde. -/
  | welBijplakken
  deriving DecidableEq, Repr

/-- Hoeveel moet er bij één zegel van vorig jaar? `none`: daarover zijn geen bedragen opgezocht. -/
def bijplakken (u : Uitleg) (kerstOfNieuwjaar : Bool) (d : Datum) (gram : Nat) : Option Nat :=
  (gewoonTarief d gram).map fun tarief =>
    if u = .nietBijplakken && kerstOfNieuwjaar && decemberperiode.geldtOp d then 0 else tarief - zegelwaarde

/-- Het beding over oude zegels: voor iedereen gelijk, over de prijs, en onduidelijk omdat PostNL zichzelf tegenspreekt. -/
def beding : BurgerlijkWetboek.Voorwaardenbeding := { voorMeerOvereenkomsten := true, kern := true, duidelijk := false }

/-- De uitleg die voor een consument geldt (art. 6:238 lid 2 BW). -/
def geldendeUitleg (d : Datum) (gram : Nat) (u : Uitleg) : Bool :=
  BurgerlijkWetboek.art6_238_lid2_prevaleert (BurgerlijkWetboek.art6_236_consument true false) beding
    [.nietBijplakken, .welBijplakken] (fun u => (bijplakken u true d gram).getD 0) u

/-- Wat PostNL met een kaart uit de brievenbus doet, als er één oude zegel en `extra` cent op zit. -/
def reactie (u : Uitleg) (d : Datum) (gram extra : Nat) : Reactie :=
  art19_reactie (art18_verplicht postNL (kaart gram) .binnenNederland .brievenbusVanVerlener) false
    (!(bijplakken u true d gram).any (· ≤ extra))

/-! ## De uitkomst -/

/-- De kaart valt onder de universele postdienst, dus PostNL moet hem in beginsel vervoeren. -/
theorem kaart_verplicht (gram : Nat) (h : gram ≤ 50) :
    art18_verplicht postNL (kaart gram) .binnenNederland .brievenbusVanVerlener = true := by
  have hu : art16_universeel (kaart gram) .binnenNederland = true := by
    rw [brief_universeel _ _ rfl]; exact decide_eq_true (Nat.le_trans h (by decide))
  have hv : art2_lid1_g_verlener postNL = true := by decide
  have hm : Postregeling2009.art2_maten (kaart gram) = true := rfl
  simp [art18_verplicht, hu, hv, hm, Postbesluit2009.art7_lid1_aangeboden]

/-- **De uitkomst**: ja, de zegels zijn nog te gebruiken. Voor elke kerst- of nieuwjaarskaart tot en met 50 gram binnen Nederland geldt
vandaag:

1. de periode op de verpakking is voorbij, maar vandaag valt wel in de decemberperiode van dit jaar;
2. van de twee uitleggen geldt alleen de gunstigste: er hoeft niets bij;
3. PostNL moet de kaart met één oude zegel vervoeren. -/
theorem uitkomst (gram : Nat) (h : gram ≤ 50) :
    opDeVerpakking.geldtOp vandaag = false ∧ decemberperiode.geldtOp vandaag = true ∧
    geldendeUitleg vandaag gram .nietBijplakken = true ∧ geldendeUitleg vandaag gram .welBijplakken = false ∧
    bijplakken .nietBijplakken true vandaag gram = some 0 ∧
    reactie .nietBijplakken vandaag gram 0 = .vervoeren := by
  have hp : decemberperiode.geldtOp vandaag = true := by decide
  have ht : gewoonTarief vandaag gram = some (if gram ≤ 20 then 140 else 280) := by
    simp [gewoonTarief, vandaag, Nat.not_lt.2 h]
  have h0 : bijplakken .nietBijplakken true vandaag gram = some 0 := by
    unfold bijplakken; rw [ht, hp]; rfl
  have h1 : bijplakken .welBijplakken true vandaag gram = some (if gram ≤ 20 then 19 else 159) := by
    have hw : (decide (Uitleg.welBijplakken = .nietBijplakken) && true && decemberperiode.geldtOp vandaag) = false := rfl
    unfold bijplakken; rw [ht, hw]
    by_cases hg : gram ≤ 20 <;> simp [hg, zegelwaarde]
  refine ⟨by decide, hp, ?_, ?_, h0, ?_⟩
  · simp [geldendeUitleg, BurgerlijkWetboek.art6_238_lid2_prevaleert, BurgerlijkWetboek.art6_236_consument,
      BurgerlijkWetboek.art6_231_a_algemeneVoorwaarde, beding, h0]
  · simp only [geldendeUitleg, BurgerlijkWetboek.art6_238_lid2_prevaleert, h0, h1, List.all_cons, Option.getD_some]
    split <;> simp
  · simp [reactie, kaart_verplicht gram h, h0, art19_reactie]

/-- **Op zeker spelen.** Volgt PostNL toch de strenge uitleg, dan mag zij een kaart met alleen de oude zegel weigeren. Met 19 cent erbij
(boven 20 gram: € 1,59) kan dat ook dan niet. -/
theorem strengeUitleg :
    reactie .welBijplakken vandaag 20 0 = .magWeigeren ∧ reactie .welBijplakken vandaag 20 18 = .magWeigeren ∧
    reactie .welBijplakken vandaag 20 19 = .vervoeren ∧ reactie .welBijplakken vandaag 50 158 = .magWeigeren ∧
    reactie .welBijplakken vandaag 50 159 = .vervoeren := by decide

/-- **Na 2 januari 2027 moet er altijd iets bij**, welke uitleg je ook kiest: 31 cent tot en met 20 gram en € 1,83 daarboven. Voor
gewone post geldt dat ook in december al, tegen het tarief van 2026. -/
theorem naDeDecemberperiode (u : Uitleg) (kerst : Bool) :
    bijplakken u true ⟨2027, 1, 2⟩ 20 = (if u = .nietBijplakken then some 0 else some 31) ∧
    bijplakken u kerst ⟨2027, 1, 3⟩ 20 = some 31 ∧ bijplakken u kerst ⟨2027, 1, 3⟩ 21 = some 183 ∧
    bijplakken u false vandaag 20 = some 19 := by
  cases u <;> cases kerst <;> decide

/-! ## Wanneer komt de kaart aan? -/

set_option maxRecDepth 8000 in
/-- PostNL belooft voor decemberzegels "binnen 4 bezorgdagen". Een kaart van vandaag is er dan uiterlijk zaterdag 2 januari 2027. Voor gewone
post is de norm van art. 4a van het Postbesluit twee bezorgdagen, dus woensdag 30 december: tweede kerstdag, zondag en maandag tellen
niet. Of die norm ook voor kerstpost geldt, staat in `langzamer`. -/
theorem bezorging :
    Postbesluit2009.art4a_uiterlijk .gewoon vandaag.nr = some (Datum.nr ⟨2026, 12, 30⟩) ∧
    Postbesluit2009.bezorgdagNa .gewoon 4 vandaag.nr = Datum.nr ⟨2027, 1, 2⟩ := by decide

/-- **De drukke weken dekken niet de hele decemberperiode.** Volgens de staatssecretaris is de bezorgtijd van kerstpost "niet
gereguleerd", met een beroep op art. 3 van de Postregeling ([Aanhangsel Handelingen II 2017/18,
1088](https://zoek.officielebekendmakingen.nl/ah-tk-20172018-1088.html)). Dat artikel staat hoogstens 21 dagen in december toe, en de
decemberzegel loopt 55 dagen. Een periode van 7 tot en met 27 december zou wel mogen; dan geldt de termijn niet voor een kaart uit de
brievenbus. Welke periode PostNL voor 2026 heeft aangewezen, is niet gevonden. -/
theorem langzamer :
    Postregeling2009.art3_lid2_magPeriode decemberperiode = false ∧
    Datum.nr ⟨2027, 1, 2⟩ - Datum.nr ⟨2026, 11, 9⟩ + 1 = 55 ∧
    Postregeling2009.art3_termijnGeldt (some decemberperiode) vandaag false false = true ∧
    Postregeling2009.art3_termijnGeldt (some ⟨⟨2026, 12, 7⟩, some ⟨2026, 12, 27⟩⟩) vandaag false false = false := by decide

end Wetgeving.Postwet2009.Scenarios.DecemberzegelsVanVorigJaar
