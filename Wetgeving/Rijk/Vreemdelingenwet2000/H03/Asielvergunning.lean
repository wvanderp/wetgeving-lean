import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenwet 2000, art. 28–29d, 32 en 44: de verblijfsvergunning asiel

Bron: BWBR0011823, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

Sinds 12 juni 2026 (Stb. 2026, 127) is er één asielvergunning zonder einddatum, met vijf gronden. De *verblijfstitel*, het document, loopt wel af (art. 9
lid 3 en 4), maar de vergunning vervalt daarmee niet (art. 9 lid 9). Vluchtelingen en subsidiair beschermden zijn uit elkaar gehaald. Dat verschil telt vooral
bij nareis: art. 29c voor het gezin van een vluchteling, art. 29d voor dat van een subsidiair beschermde.

Of iemand vluchteling is of subsidiaire bescherming krijgt, staat in de Kwalificatieverordening en is hier invoer.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De gronden voor een vergunning van art. 28. -/
@[artikel "28" 1, artikel "29" 1, artikel "29a" 1, artikel "29b" 1]
inductive Asielgrond where
  /-- Art. 29: vluchtelingenstatus. -/
  | vluchteling
  /-- Art. 29a: subsidiairebeschermingsstatus. -/
  | subsidiair
  /-- Art. 29b: gezinslid volgens art. 23 lid 1 van de Kwalificatieverordening. -/
  | gezinslid
  /-- Art. 29c: nareis bij een vluchteling. -/
  | nareisVluchteling
  /-- Art. 29d: nareis bij een subsidiair beschermde. -/
  | nareisSubsidiair
  /-- Art. 28 lid 1 onder c 3°: de verantwoordelijkheid voor een vluchteling is aan Nederland overgedragen. -/
  | overgenomen
  deriving DecidableEq, Repr

vereist Kwalificatieverordening art "13" voor Asielgrond omdat "art. 29: wie de vluchtelingenstatus krijgt"
vereist Kwalificatieverordening art "18" voor Asielgrond omdat "art. 29a: wie de subsidiairebeschermingsstatus krijgt"
vereist Kwalificatieverordening art "23" lid 1 voor Asielgrond omdat "art. 29b: gezinsleden"

/-- De vergunning steunt op een eigen recht op bescherming, en niet op dat van een familielid. -/
@[artikel "28" 1]
def Asielgrond.eigenBescherming : Asielgrond → Bool
  | .vluchteling | .subsidiair | .overgenomen => true
  | .gezinslid | .nareisVluchteling | .nareisSubsidiair => false

/-- Een lopende asielaanvraag in de zin van art. 28, ook een van vóór 12 juni 2026 die onder `eersteAanvraag` valt; dat laatste zegt `oudeAsielaanvraag`. -/
@[artikel "28" 1]
def art28_aanvraagLoopt (v : Verblijf) (oudeAsielaanvraag : Bool := false) : Bool :=
  match v.procedure with
  | some (.asielaanvraag _) => true
  | some (.eersteAanvraag _) => oudeAsielaanvraag
  | _ => false

/-! ## Nareis -/

/-- De gezinsleden van art. 29c lid 1. -/
@[artikel "29c" 1]
inductive Gezinslid where
  /-- a. -/
  | echtgenoot (meerderjarig : Bool)
  /-- b: biologisch of geadopteerd. -/
  | kind (minderjarig : Bool)
  /-- c. -/
  | ouder
  /-- d: gelijktijdig met een ouder aangevraagd en ten laste van die ouder. -/
  | broerOfZus (minderjarig gelijktijdigMetOuder tenLasteVanOuder : Bool)
  deriving DecidableEq, Repr

/-- Art. 29c lid 1 onder a–d: ouders, broers en zussen kunnen alleen nareizen bij een alleenstaande minderjarige. -/
@[artikel "29c" 1]
def Gezinslid.genoemd (hoofdIsAlleenstaandeMinderjarige : Bool) : Gezinslid → Bool
  | .echtgenoot meerderjarig => meerderjarig
  | .kind minderjarig => minderjarig
  | .ouder => hoofdIsAlleenstaandeMinderjarige
  | .broerOfZus m g l => hoofdIsAlleenstaandeMinderjarige && m && g && l

/-- Een verzoek om nareis. -/
@[artikel "29c", artikel "29d"]
structure Nareis where
  gezinslid : Gezinslid
  hoofdIsAlleenstaandeMinderjarige : Bool := false
  /-- Op het tijdstip van binnenkomst van de hoofdpersoon hoorde het gezinslid al bij het gezin. -/
  gezinBijBinnenkomst : Bool := true
  /-- De dag waarop de hoofdpersoon de vergunning kreeg. -/
  vergunningHoofdpersoon : Dag
  /-- De dag van nareis, of eerder die van de aanvraag van een machtiging tot voorlopig verblijf. -/
  nagereisdOfAangevraagd : Dag
  /-- Art. 29c lid 2: de overschrijding is objectief verschoonbaar (oordeel). -/
  verschoonbaar : Bool := false
  /-- Art. 29d lid 2 onder b: de hoofdpersoon heeft zelfstandig en duurzaam voldoende middelen. -/
  voldoendeMiddelen : Bool := true
  /-- Art. 29d lid 2 onder c: de hoofdpersoon heeft huisvesting; een doorstroomlocatie telt mee. -/
  huisvesting : Bool := true
  deriving DecidableEq, Repr

/-- De eis die art. 29c en 29d delen. -/
@[artikel "29c" 1, artikel "29d" 1]
def Nareis.behoordeTotGezin (n : Nareis) : Bool := n.gezinslid.genoemd n.hoofdIsAlleenstaandeMinderjarige && n.gezinBijBinnenkomst

/-- Art. 29c lid 1 en 2: het gezinslid van een vluchteling komt in aanmerking als het binnen drie maanden is nagereisd of dan een machtiging is
gevraagd, of als te laat zijn verschoonbaar is. -/
@[artikel "29c" 1, artikel "29c" 2]
def art29c_komtInAanmerking (n : Nareis) : Bool :=
  n.behoordeTotGezin && (decide (n.nagereisdOfAangevraagd ≤ Kalender.maandenLater n.vergunningHoofdpersoon 3) || n.verschoonbaar)

/-- Art. 29d lid 2 en 3: op dag `op` kan de vergunning van een gezinslid van een subsidiair beschermde worden geweigerd. De eisen van middelen en huisvesting
gelden niet als de hoofdpersoon een alleenstaande minderjarige is; de wachttijd van twee jaar wel. -/
@[artikel "29d" 2, artikel "29d" 3]
def art29d_kanWeigeren (n : Nareis) (op : Dag) : Bool :=
  decide (op < Kalender.jarenLater n.vergunningHoofdpersoon 2) ||
    (!n.hoofdIsAlleenstaandeMinderjarige && (!n.voldoendeMiddelen || !n.huisvesting))

/-- Art. 29d: het gezinslid van een subsidiair beschermde komt in aanmerking en geen weigeringsgrond doet zich voor. -/
@[artikel "29d" 1]
def art29d_zonderWeigeringsgrond (n : Nareis) (op : Dag) : Bool := n.behoordeTotGezin && !art29d_kanWeigeren n op

vereist Vreemdelingenbesluit2000 art "3.105" voor art29d_kanWeigeren omdat "lid 2 onder b: wanneer middelen voldoende en duurzaam zijn"

/-- **Het gezin van een vluchteling hoeft niet te wachten, dat van een subsidiair beschermde twee jaar.** Wie zich in de eerste maanden meldt en aan alles
voldoet, komt bij een vluchteling in aanmerking en kan bij een subsidiair beschermde worden geweigerd, zelfs als die een kind zonder begeleiding is. -/
theorem nareis_verschil (n : Nareis) (op : Dag) (hg : n.behoordeTotGezin = true)
    (ht : n.nagereisdOfAangevraagd ≤ Kalender.maandenLater n.vergunningHoofdpersoon 3) (ho : op < Kalender.jarenLater n.vergunningHoofdpersoon 2) :
    art29c_komtInAanmerking n = true ∧ art29d_kanWeigeren n op = true ∧ art29d_zonderWeigeringsgrond n op = false := by
  simp [art29c_komtInAanmerking, art29d_zonderWeigeringsgrond, art29d_kanWeigeren, hg, ht, ho]

/-- Na twee jaar kan een kind zonder begeleiding zijn ouders laten overkomen, ook zonder inkomen of woning. -/
theorem art29d_kindNaTweeJaar (n : Nareis) (op : Dag) (hk : n.hoofdIsAlleenstaandeMinderjarige = true) (ho : Kalender.jarenLater n.vergunningHoofdpersoon 2 ≤ op) :
    art29d_kanWeigeren n op = false := by
  simp [art29d_kanWeigeren, hk, Nat.not_lt.2 ho]

/-- Een meerderjarige kan zijn ouders, broers of zussen niet laten nareizen, bij geen van beide statussen. -/
theorem nareis_geenOudersVanMeerderjarige (n : Nareis) (op : Dag) (hm : n.hoofdIsAlleenstaandeMinderjarige = false)
    (hg : n.gezinslid = .ouder ∨ ∃ a b c, n.gezinslid = .broerOfZus a b c) :
    art29c_komtInAanmerking n = false ∧ art29d_zonderWeigeringsgrond n op = false := by
  rcases hg with h | ⟨a, b, c, h⟩ <;>
    simp [art29c_komtInAanmerking, art29d_zonderWeigeringsgrond, Nareis.behoordeTotGezin, Gezinslid.genoemd, h, hm]

/-! ## Ingang, verblijfstitel en einde -/

/-- Art. 44 lid 2: de vergunning gaat in op de dag na de bekendmaking. Tot 12 juni 2026 was dat de dag waarop de aanvraag was ontvangen. De ingangsdatum
staat niet in de lijst van art. IX lid 6; de nieuwe regel geldt dus ook als de aanvraag ouder is. -/
@[artikel "44" 2]
def art44_lid2_ingang (bekendmaking : Dag) : Dag := bekendmaking + 1

/-- Art. 9 lid 3: de titel van een beschermde zelf duurt drie jaar en kan telkens met drie jaar worden verlengd. Dit is de eerste dag zonder geldige titel. -/
@[artikel "9" 3]
def art9_lid3_titelTot (ingang : Dag) (verlengingen : Nat := 0) : Dag := Kalender.jarenLater ingang (3 * (verlengingen + 1))

/-- Art. 9 lid 2, 3 en 4: tot wanneer de titel geldt. Een gezinslid volgt de titel van de hoofdpersoon. -/
@[artikel "9" 3, artikel "9" 4]
def Asielgrond.titelTot (g : Asielgrond) (ingang titelHoofdpersoonTot : Dag) (verlengingen : Nat := 0) : Dag :=
  if g.eigenBescherming then art9_lid3_titelTot ingang verlengingen else titelHoofdpersoonTot

/-- Art. 9 lid 9: de vergunning vervalt niet doordat de titel afloopt. Alleen een intrekking maakt er een eind aan. -/
@[artikel "9" 9, artikel "44" 2]
def asielvergunning (bekendmaking : Dag) (ingetrokken : Option Dag := none) : Vergunning :=
  { soort := .asiel, vanaf := art44_lid2_ingang bekendmaking, tot := ingetrokken }

/-- **Een verlopen asieldocument maakt het verblijf niet onrechtmatig.** Ook na de laatste dag van de titel is er rechtmatig verblijf onder c, en geeft de
minister weer een titel af. -/
theorem art9_lid9_titelVerlopen (bekendmaking op : Dag) (n : Nat) (_ : art9_lid3_titelTot (art44_lid2_ingang bekendmaking) n ≤ op)
    (h : art44_lid2_ingang bekendmaking ≤ op) :
    let v : Verblijf := { status := .andere, vergunningen := [asielvergunning bekendmaking] }
    art8_gronden v op = [.c] ∧ art9_document v op false = true := by
  have : art8_gronden { status := .andere, vergunningen := [asielvergunning bekendmaking] } op = [.c] := by
    simp [art8_gronden, art1_vreemdeling, asielvergunning, Vergunning.bestaanbaar, Vergunning.geldtOp, Vergunningsoort.grond,
      Verblijf.alsGemeenschapsonderdaan, h]
  exact ⟨this, by simp [art9_document, this, art9_documentVoor]⟩

/-- Stb. 2026, 127, art. IX lid 8: een vergunning voor bepaalde tijd die op 12 juni 2026 geldig was, is vanaf dan een vergunning zonder einddatum. De oude
einddatum is voortaan die van de titel. Was zij al verlopen, dan verandert er niets. -/
def stb2026_127_artIX_lid8 (v : Vergunning) : Vergunning × Option Dag :=
  if v.soort = .asiel ∧ v.geldtOp pactdatum.nr = true then ({ v with tot := none }, v.tot) else (v, none)

/-- Wie op 12 juni 2026 een geldige asielvergunning had, houdt haar na de oude einddatum. -/
theorem stb2026_127_artIX_lid8_blijft (v : Vergunning) (op : Dag) (hs : v.soort = .asiel) (h : v.geldtOp pactdatum.nr = true) (ho : pactdatum.nr ≤ op) :
    (stb2026_127_artIX_lid8 v).1.geldtOp op = true := by
  have hv : v.vanaf ≤ pactdatum.nr := by
    simp only [Vergunning.geldtOp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  rw [stb2026_127_artIX_lid8, ite_eq_left ⟨hs, h⟩]
  simp [Vergunning.geldtOp, Nat.le_trans hv ho]

/-- **Eén dag te vroeg verlopen, en de omzetting gaat voorbij.** Een vergunning tot 12 juni 2026 gold die dag niet meer en is dus afgelopen. -/
theorem stb2026_127_artIX_lid8_grens (vanaf op : Dag) :
    stb2026_127_artIX_lid8 ⟨.asiel, vanaf, some pactdatum.nr⟩ = (⟨.asiel, vanaf, some pactdatum.nr⟩, none) ∧
    (pactdatum.nr ≤ op → (⟨.asiel, vanaf, some pactdatum.nr⟩ : Vergunning).geldtOp op = false) := by
  unfold stb2026_127_artIX_lid8
  generalize pactdatum.nr = p
  exact ⟨by simp [Vergunning.geldtOp], fun h => by simp [Vergunning.geldtOp, Nat.not_lt.2 h]⟩

/-- Art. 32 lid 3: bij intrekking bij de hoofdpersoon verliezen gezinsleden met een afgeleide vergunning de hunne tegelijk. -/
@[artikel "32" 3]
def art32_lid3_gaatMee (g : Asielgrond) (hoofdpersoonIngetrokken : Bool) : Bool := hoofdpersoonIngetrokken && !g.eigenBescherming

/-- Een gezinslid is hier zo zeker als de hoofdpersoon: de titel loopt met de zijne af en de vergunning valt met de zijne weg. Wie zelf is erkend, heeft
daar geen last van. -/
theorem gezinslid_volgt (g : Asielgrond) (i t : Dag) (n : Nat) :
    (g.eigenBescherming = false → g.titelTot i t n = t ∧ art32_lid3_gaatMee g true = true) ∧
    (g.eigenBescherming = true → art32_lid3_gaatMee g true = false) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [Asielgrond.titelTot, art32_lid3_gaatMee, h]

end Wetgeving.Vreemdelingenwet2000
