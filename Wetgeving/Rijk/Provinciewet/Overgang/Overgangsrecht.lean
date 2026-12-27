import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.Overgang.Overgangsrecht
import Wetgeving.Rijk.Provinciewet.H04.Commissaris

/-!
# Provinciewet, titel VII: overgangsrecht (art. 281–283)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 281: geldt een besluit van vóór deze wet nog op deze dag? Een algemeen verbindend voorschrift dat met deze wet strijdt, vervalt twee jaar na de inwerkingtreding als het dan niet is aangepast. -/
@[artikel "281" 1, artikel "281" 2]
def art281_geldt (b : Gemeentewet.OudBesluit) (inwerkingtreding dag : Dag) : Bool :=
  let grens := Kalender.jarenLater inwerkingtreding 2
  !b.algemeenVerbindend || !b.inStrijdMetDezeWet || b.aangepast.any (· ≤ grens) || decide (dag ≤ grens)

/-- Art. 282: voor wie de verrekening van neveninkomsten niet geldt: wie bij de invoering al gedeputeerde of commissaris was en dat zonder onderbreking in dezelfde provincie bleef. -/
@[artikel "282"]
def art282_uitgezonderd (z : Gemeentewet.Zittende) : Bool := z.zatBijInwerkingtreding && z.zelfdeAmbt && z.zelfdeGemeente && !z.onderbroken

/-- Wat voor een zittende bestuurder wegvalt: de bestemming van een inkomst als art. 43 lid 5–8 en 65 niet gelden. Alleen verrekening verandert dan; art. 43 lid 4 blijft staan. -/
@[artikel "282"]
def art282_bestemming (z : Gemeentewet.Zittende) (deeltijd : Bool) (i : Gemeentewet.Inkomst) : Gemeentewet.Bestemming :=
  if art282_uitgezonderd z && i == .andereNevenfunctie then .behouden else bestemming deeltijd i

/-- Welke leden van art. 65 art. 282 voor een zittende commissaris uitzondert. -/
@[artikel "282"]
def art282_ledenArt65 : List Nat := [6, 7, 8]

/-- **Art. 282 telt de leden van art. 65 één te ver, net als art. 65 zelf.** Voor de gedeputeerde begint het bij lid 5 van art. 43, voor de commissaris bij lid 6 van art. 65, terwijl lid 5 van beide artikelen hetzelfde regelt. Lid 8 van art. 65 gaat over beslag, niet
over neveninkomsten. -/
@[verkeerdeVerwijzing in "282", staat "65" lid 6 en "65" lid 7 en "65" lid 8, bedoeld "65" lid 5 en "65" lid 6 en "65" lid 7]
theorem art282_nummers : 5 ∉ art282_ledenArt65 ∧ 8 ∈ art282_ledenArt65 ∧ art65_verwijzingen.any (fun v => v.2 == 7) = true := by decide

/-- Elke voorwaarde telt: een onderbreking, een ander ambt of een andere provincie maakt een einde aan het voorrecht. Zonder voorrecht wordt verrekend. -/
theorem art282_elkeEis (a o b c : Bool) (d : Bool) : art282_uitgezonderd ⟨a, o, b, c⟩ = (a && !o && b && c) ∧ art282_bestemming ⟨true, false, true, true⟩ d .andereNevenfunctie = .behouden ∧ art282_bestemming ⟨true, false, true, true⟩ d .ambtshalveNevenfunctie = .gemeentekas ∧
    art282_bestemming ⟨true, true, true, true⟩ false .andereNevenfunctie = .verrekend := by cases a <;> cases o <;> cases b <;> cases c <;> cases d <;> decide

/-- Welke regels over geheimhouding op een stuk van toepassing zijn (art. 283). -/
@[artikel "283"]
inductive Geheimhoudingsregime where
  /-- Art. 91 zoals het luidde. -/
  | oudArtikel91
  /-- Hoofdstuk VA: art. 84–86. -/
  | hoofdstukVA
  deriving DecidableEq, Repr

/-- Art. 283: beslissend is de dag waarop de geheimhouding is opgelegd. `inwerkingtreding`: die van art. II van de Wet bevorderen integriteit en functioneren decentraal bestuur. -/
@[artikel "283"]
def art283_regime (inwerkingtreding opgelegd : Dag) (opGrondVanArt91 : Bool) : Geheimhoudingsregime := if opGrondVanArt91 && decide (opgelegd < inwerkingtreding) then .oudArtikel91 else .hoofdstukVA

/-- Een oud geheim blijft onder de oude regels, ook als het stuk nu pas wordt opgevraagd; op de dag van de wijziging zelf gelden de nieuwe. -/
theorem art283_grens (i : Dag) : art283_regime (i + 1) i true = .oudArtikel91 ∧ art283_regime i i true = .hoofdstukVA ∧ art283_regime (i + 1) i false = .hoofdstukVA := by simp [art283_regime]

end Wetgeving.Provinciewet
