-- Snipe For Animals - Suite
-- Tabs: Farm / Train / Guns / Upgrades / Trails / Travel
-- Standalone Luau for any executor. Re-running replaces the previous instance.

local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local CollectionService = game:GetService("CollectionService")
local UserInputService = game:GetService("UserInputService")
local HttpService = game:GetService("HttpService")

local LocalPlayer = Players.LocalPlayer
local PlayerGui = LocalPlayer:WaitForChild("PlayerGui")
local Shared = ReplicatedStorage:WaitForChild("Shared")
local Remotes = ReplicatedStorage:WaitForChild("Remotes")

local HerdShoot = Remotes:WaitForChild("HerdShoot")
local HerdKill = Remotes:WaitForChild("HerdKill")
local HerdRefused = Remotes:WaitForChild("HerdRefused")
local EggAction = Remotes:WaitForChild("EggAction")
local EggState = Remotes:WaitForChild("EggState")
local AfkBoost = Remotes:WaitForChild("AfkBoost")
local AfkUpgrade = Remotes:WaitForChild("AfkUpgrade")
local AfkLeave = Remotes:WaitForChild("AfkLeave")
local GunShopBuy = Remotes:WaitForChild("GunShopBuy")
local GunShopEquip = Remotes:WaitForChild("GunShopEquip")
local GunShopResult = Remotes:WaitForChild("GunShopResult")
local FarmUpgrade = Remotes:WaitForChild("FarmUpgrade")
local FreeChestClaim = Remotes:WaitForChild("FreeChestClaim")
local OfflineEarnings = Remotes:WaitForChild("OfflineEarnings")
local ChristmasPass = Remotes:WaitForChild("ChristmasPass")
local ClaimTrail = Remotes:WaitForChild("ClaimTrail")
local EquipTrail = Remotes:WaitForChild("EquipTrail")

local function safeRequire(name)
	local mod = Shared:FindFirstChild(name)
	if not mod then
		return nil
	end
	local ok, result = pcall(require, mod)
	if ok then
		return result
	end
	return nil
end

local ScopeReach = safeRequire("ScopeReach")
local Eggs = safeRequire("Eggs")
local GunShop = safeRequire("GunShop")
local AfkStation = safeRequire("AfkStation")
local FarmMod = safeRequire("Farm")
local Clock = safeRequire("Clock")
local AnimalIndex = safeRequire("AnimalIndex")

local env = _G
pcall(function()
	if type(getgenv) == "function" then
		env = getgenv()
	end
end)
local previousSettings = nil
if type(env.SnipeSuite) == "table" and type(env.SnipeSuite.Settings) == "table" then
	previousSettings = env.SnipeSuite.Settings
end
if type(env.SnipeSuiteCleanup) == "function" then
	pcall(env.SnipeSuiteCleanup)
end
if type(env.SnipeFarmCleanup) == "function" then
	pcall(env.SnipeFarmCleanup)
end

-- Settings ------------------------------------------------------------------

local Settings = {
	AutoFarm = false,       -- parks on the scope line
	AutoSnipe = false,      -- shoots the highest-value animal in reach
	AutoPlace = false,      -- keeps the best pets equipped
	LuckySnipe = false,     -- spend Lucky Snipes on shots
	AutoTrain = false,      -- park at your AFK training station
	AutoBoost = false,      -- click the x2 Tap targets while training
	AutoAfkUpgrade = false, -- buy the next AFK target level when affordable
	AutoBuyGun = false,     -- walk to the gun shop and buy the best affordable gun
	AutoEquipGun = false,   -- keep the best owned gun equipped
	AutoFarmUpgrade = false,-- buy the next fence level when affordable
	AutoFreeChest = false,  -- claim the Free Chest when eligible
	AutoOfflineClaim = false, -- claim Welcome Back (offline) earnings
	AutoXmasPass = false,   -- claim Xmas Pass tier rewards and finished quests
	IndexHunt = false,      -- prefer animals not yet unlocked in the Animal Index
	MaxZoom = false,        -- keep ScopeZoom at the max the scope allows
	AutoClaimTrails = false,-- claim completed Animal Index region trails
	AutoEquipBestTrail = false, -- equip the best claimed trail
	ShotDelay = 0.42,       -- server shot cooldown is 0.3s
}

-- Always start fresh: every toggle defaults OFF on execute.
-- Only the numeric shot delay carries over so tuning survives reloads.
if type(previousSettings) == "table" then
	local delay = previousSettings.ShotDelay
	if type(delay) == "number" and delay >= 0.3 and delay <= 2 then
		Settings.ShotDelay = delay
	end
end

-- State ---------------------------------------------------------------------

local running = true
local connections = {}
local function track(conn)
	table.insert(connections, conn)
	return conn
end

local padPart = nil
local gunShopPad = nil
local herdView = workspace:FindFirstChild("HerdView")
local stagesContainer = workspace:FindFirstChild("Stages")
local cashCache = {}
local blocked = {}
local caughtIds = {}
local caughtSession = 0
local shots = 0
local nextAllowed = 0
local lastTeleportAt = 0
local lastPurgeAt = 0
local currentEdge = nil
local currentTarget = nil
local petState = nil
local lastPetSig = nil
local needEquip = true
local lastEquipAt = 0
local lastSyncAt = 0
local suppressEquipUntil = 0

local lastAfkTeleportAt = 0
local lastBoostClick = 0
local boostClicks = 0
local clickedTaps = {}
local lastAfkUpgradeAt = 0
local afkUpgrades = 0

local lastShopTeleportAt = 0
local shopActionAt = 0
local gunBuys = 0
local gunEquips = 0
local lastGunAction = nil
local gunBuyBackoffUntil = 0
local gunEquipBackoffUntil = 0
local gunResultText = nil
local gunResultOk = nil

local lastFarmUpgradeAt = 0
local farmUpgrades = 0
local passClaims = 0
local passCache = { raw = nil, data = nil }
local passAttempt = { key = nil, tries = 0, nextAt = 0 }

local freeChest = { state = "unknown", lastTryAt = -1e9, attempts = 0, groupCheckAt = 0 }
local offline = { ready = false, amount = 0, seconds = 0, double = false, claims = 0, nextAskAt = 0, nextClaimAt = 0 }

local trailClaims = 0
local trailEquips = 0
local trailActionAt = 0
local trailLastKey = nil
local unlockedRaw = nil
local unlockedSet = {}

local lastLoopError = nil

-- Helpers -------------------------------------------------------------------

local function fmt(n)
	n = tonumber(n) or 0
	if n >= 1e12 then
		return string.format("%.1fT", n / 1e12)
	elseif n >= 1e9 then
		return string.format("%.2fB", n / 1e9)
	elseif n >= 1e6 then
		return string.format("%.2fM", n / 1e6)
	elseif n >= 1e3 then
		return string.format("%.1fK", n / 1e3)
	end
	return tostring(math.floor(n + 0.5))
end

local function clockNow()
	if Clock and type(Clock.now) == "function" then
		local ok, value = pcall(Clock.now)
		if ok and type(value) == "number" then
			return value
		end
	end
	return os.time()
end

local function cashFor(name)
	local cached = cashCache[name]
	if cached ~= nil then
		return cached
	end
	local cash = 0
	if Eggs then
		local ok, value = pcall(Eggs.petCash, name)
		if ok and type(value) == "number" then
			cash = value
		end
	end
	cashCache[name] = cash
	return cash
end

local function getPad()
	if padPart and padPart.Parent then
		return padPart
	end
	for _, obj in ipairs(CollectionService:GetTagged("ScopeZone")) do
		if obj:IsA("BasePart") then
			padPart = obj
			return obj
		end
	end
	return nil
end

local function getGunShopPad()
	if gunShopPad and gunShopPad.Parent then
		return gunShopPad
	end
	for _, obj in ipairs(CollectionService:GetTagged("GunShopPad")) do
		if obj:IsA("BasePart") then
			gunShopPad = obj
			return obj
		end
	end
	return nil
end

local function charOnPad(ch)
	local pad = getPad()
	if not pad or not ch then
		return false
	end
	local root = ch:GetPivot().Position
	local rel = pad.CFrame:PointToObjectSpace(root)
	local half = pad.Size * 0.5
	return math.abs(rel.X) <= half.X - 2
		and math.abs(rel.Z) <= half.Z - 1
		and rel.Y >= -1
		and rel.Y <= 8
end

local function parkCharacter()
	local ch = LocalPlayer.Character
	if not ch or not ch.PrimaryPart then
		return false
	end
	local hum = ch:FindFirstChildOfClass("Humanoid")
	if hum and hum.Health <= 0 then
		return false
	end
	if charOnPad(ch) then
		return true
	end
	local pad = getPad()
	if not pad then
		return false
	end
	local dest = pad.CFrame * CFrame.new(0, 3.5, 0)
	lastTeleportAt = os.clock()
	pcall(function()
		ch:PivotTo(CFrame.new(dest.Position))
	end)
	return charOnPad(ch)
end

local function nearPart(part, maxDist)
	local ch = LocalPlayer.Character
	if not part or not ch then
		return false
	end
	local ok, dist = pcall(function()
		return (ch:GetPivot().Position - part.Position).Magnitude
	end)
	return ok and dist <= (maxDist or 12)
end

local function syncZoom()
	if not ScopeReach then
		return
	end
	local ok, maxZoom = pcall(ScopeReach.maxZoomOf, LocalPlayer)
	if ok and type(maxZoom) == "number" then
		local current = tonumber(LocalPlayer:GetAttribute("ScopeZoom"))
		if not current or math.abs(current - maxZoom) > 0.001 then
			LocalPlayer:SetAttribute("ScopeZoom", maxZoom)
		end
	end
end

local function getEdge()
	if not ScopeReach then
		return nil
	end
	local ok, edge = pcall(function()
		return ScopeReach.edge(ScopeReach.maxZoomOf(LocalPlayer))
	end)
	if ok and type(edge) == "number" then
		return edge
	end
	return nil
end

local function stageTextAtEdge(edge)
	if type(edge) ~= "number" then
		return "-"
	end
	if not stagesContainer or not stagesContainer.Parent then
		stagesContainer = workspace:FindFirstChild("Stages")
	end
	if not stagesContainer then
		return "-"
	end
	local bestIdx, bestName = nil, nil
	for _, stage in ipairs(stagesContainer:GetChildren()) do
		local idx = tonumber(string.match(stage.Name, "^Stage(%d+)$"))
		if idx then
			local startZ = stage:GetAttribute("StartZ")
			local endZ = stage:GetAttribute("EndZ")
			if type(startZ) == "number" and type(endZ) == "number" then
				local lo = math.min(startZ, endZ)
				if edge > lo + 1 and (not bestIdx or idx > bestIdx) then
					bestIdx = idx
					bestName = tostring(stage:GetAttribute("StageName") or stage.Name)
				end
			end
		end
	end
	if bestIdx then
		return string.format("%s (S%d)", bestName, bestIdx)
	end
	return "-"
end

local function purgeBlocked(now)
	for id, expiresAt in pairs(blocked) do
		if expiresAt <= now then
			blocked[id] = nil
		end
	end
end

local function getUnlockedSet()
	local raw = LocalPlayer:GetAttribute("UnlockedAnimals")
	if raw == unlockedRaw then
		return unlockedSet
	end
	unlockedRaw = raw
	table.clear(unlockedSet)
	if type(raw) == "string" then
		for name in string.gmatch(raw, "[^,]+") do
			unlockedSet[name] = true
		end
	end
	return unlockedSet
end

-- Auto snipe ----------------------------------------------------------------

local function trySnipe(now)
	if now < nextAllowed then
		return
	end
	local ch = LocalPlayer.Character
	if not ch or not charOnPad(ch) then
		return
	end
	if now - lastTeleportAt < 0.15 then
		return
	end
	local edge = currentEdge
	if type(edge) ~= "number" then
		return
	end
	if not herdView or not herdView.Parent then
		herdView = workspace:FindFirstChild("HerdView")
	end
	if not herdView then
		return
	end

	-- Stay a hair inside the server's canShoot boundary.
	local limit = edge - 0.75
	local unlocked = getUnlockedSet()
	local best, bestCash, bestZ, bestId = nil, nil, nil, nil
	local newBest, newCash, newZ, newId = nil, nil, nil, nil
	for _, model in ipairs(herdView:GetChildren()) do
		if model:IsA("Model") then
			local id = model:GetAttribute("HerdId")
			if type(id) == "number" and not blocked[id] then
				local z = model:GetPivot().Position.Z
				if z < limit then
					local cash = cashFor(model.Name)
					if
						not best
						or cash > bestCash
						or (cash == bestCash and z > bestZ)
					then
						best, bestCash, bestZ, bestId = model, cash, z, id
					end
					if
						not unlocked[model.Name]
						and (
							not newBest
							or cash > newCash
							or (cash == newCash and z > newZ)
						)
					then
						newBest, newCash, newZ, newId = model, cash, z, id
					end
				end
			end
		end
	end

	if Settings.IndexHunt and newBest then
		best, bestCash, bestZ, bestId = newBest, newCash, newZ, newId
	end
	if not best then
		currentTarget = nil
		return
	end

	shots += 1
	currentTarget = { id = bestId, name = best.Name, cash = bestCash }
	local owned = tonumber(LocalPlayer:GetAttribute("LuckySnipes")) or 0
	local useLucky = Settings.LuckySnipe and owned > 0
	HerdShoot:FireServer(bestId, useLucky, tostring(shots))
	nextAllowed = now + Settings.ShotDelay
end

track(HerdKill.OnClientEvent:Connect(function(id, userId)
	if userId ~= LocalPlayer.UserId then
		return
	end
	if type(id) == "number" then
		blocked[id] = os.clock() + 2
		if not caughtIds[id] then
			caughtIds[id] = true
			caughtSession += 1
		end
	end
end))

track(HerdRefused.OnClientEvent:Connect(function(id, reason)
	local now = os.clock()
	if reason == "Wait" then
		nextAllowed = math.max(nextAllowed, now + Settings.ShotDelay)
	elseif reason == "Gone" or reason == "Yours" or reason == "Event" or reason == "Tutorial" then
		if type(id) == "number" then
			blocked[id] = now + 3
		end
	elseif reason == "Far" then
		if type(id) == "number" then
			blocked[id] = now + 1
		end
	elseif reason == "Loading" then
		nextAllowed = math.max(nextAllowed, now + 0.4)
	elseif reason == "Line" then
		nextAllowed = math.max(nextAllowed, now + 0.3)
	end
end))

-- Remote result listeners ----------------------------------------------------

track(GunShopResult.OnClientEvent:Connect(function(result)
	if type(result) ~= "table" then
		return
	end
	gunResultOk = result.Ok == true
	gunResultText = tostring(result.Text or "")
	if not gunResultOk then
		local now = os.clock()
		if lastGunAction == "equip" then
			gunEquipBackoffUntil = now + 4
		else
			gunBuyBackoffUntil = now + 4
		end
	end
end))

track(FreeChestClaim.OnClientEvent:Connect(function(result)
	if result == "claimed" then
		freeChest.state = "claimed"
	elseif result == "join" then
		freeChest.state = "needjoin"
	end
end))

track(OfflineEarnings.OnClientEvent:Connect(function(first, second, third)
	if first == "claimed" then
		offline.ready = false
		offline.amount = 0
		offline.seconds = 0
		offline.claims += 1
	elseif type(first) == "number" and type(second) == "number" then
		offline.ready = true
		offline.amount = first
		offline.seconds = second
		offline.double = third == true
	end
end))

-- Auto place pets -----------------------------------------------------------

local function petSig(state)
	if type(state) ~= "table" then
		return ""
	end
	local parts = {}
	for _, pet in ipairs(state.Pets or {}) do
		table.insert(
			parts,
			tostring(pet.Id)
				.. (pet.Equipped and "e" or "b")
				.. ":"
				.. tostring(math.floor((tonumber(pet.Cash) or 0) + 0.5))
		)
	end
	table.sort(parts)
	return tostring(state.MaxEquipped or 0) .. "|" .. table.concat(parts, ",")
end

track(EggState.OnClientEvent:Connect(function(state)
	if type(state) ~= "table" then
		return
	end
	petState = state
	local sig = petSig(state)
	if sig ~= lastPetSig then
		lastPetSig = sig
		if os.clock() >= suppressEquipUntil then
			needEquip = true
		end
	end
end))

local function runAutoPlace(now)
	if now - lastSyncAt > 15 then
		lastSyncAt = now
		pcall(function()
			EggAction:FireServer("Sync")
		end)
	end
	if needEquip and now - lastEquipAt > 2 then
		needEquip = false
		lastEquipAt = now
		suppressEquipUntil = now + 1.5
		pcall(function()
			EggAction:FireServer("EquipBest")
		end)
	end
end

-- AFK training --------------------------------------------------------------

local afkStation = nil
local function ensureAfkStation()
	if afkStation and afkStation.Parent then
		return afkStation
	end
	local folder = workspace:FindFirstChild("AfkStations")
	afkStation = folder and folder:FindFirstChild(tostring(LocalPlayer.UserId)) or nil
	return afkStation
end

local function afkStandCFrame()
	local station = ensureAfkStation()
	if not station then
		return nil
	end
	local origin = station:GetAttribute("Origin")
	if typeof(origin) == "CFrame" then
		-- Pad sits 2.2 studs behind the sign anchor (local +Z of this station rotation).
		return origin * CFrame.new(0, 3.05, 2.2)
	elseif typeof(origin) == "Vector3" then
		return CFrame.new(origin.X, origin.Y + 3.05, origin.Z - 2.2)
	end
	return nil
end

local function runAutoTrain(now)
	if LocalPlayer:GetAttribute("AfkTraining") == true then
		return true
	end
	local ch = LocalPlayer.Character
	if not ch or not ch.PrimaryPart then
		return false
	end
	local hum = ch:FindFirstChildOfClass("Humanoid")
	if hum and hum.Health <= 0 then
		return false
	end
	if now - lastAfkTeleportAt < 0.8 then
		return false
	end
	local dest = afkStandCFrame()
	if not dest then
		return false
	end
	lastAfkTeleportAt = now
	pcall(function()
		ch:PivotTo(dest)
	end)
	return false
end

local function runAutoBoost(now)
	if LocalPlayer:GetAttribute("AfkTraining") ~= true then
		return
	end
	if now - lastBoostClick < 0.08 then
		return
	end
	local gui = PlayerGui:FindFirstChild("AfkStation")
	if not gui then
		return
	end
	for _, d in ipairs(gui:GetDescendants()) do
		if d.Name == "Button" and d:IsA("GuiButton") then
			local tap = d.Parent
			if tap and tap.Name == "Tap" and not clickedTaps[d] then
				clickedTaps[d] = true
				lastBoostClick = now
				boostClicks += 1
				local fired = false
				if type(firesignal) == "function" then
					fired = pcall(firesignal, d.Activated)
				end
				if not fired then
					pcall(function()
						AfkBoost:FireServer(tostring(boostClicks))
					end)
				end
			end
		end
	end
	for btn in pairs(clickedTaps) do
		if not btn.Parent then
			clickedTaps[btn] = nil
		end
	end
end

local function runAutoAfkUpgrade(now)
	if now - lastAfkUpgradeAt < 1.2 then
		return
	end
	local level = tonumber(LocalPlayer:GetAttribute("AfkTargetLevel")) or 1
	local nxt = nil
	if AfkStation then
		local ok, result = pcall(AfkStation.after, level)
		if ok then
			nxt = result
		end
	end
	if not nxt or type(nxt.Price) ~= "number" then
		return
	end
	local money = tonumber(LocalPlayer:GetAttribute("Money")) or 0
	if money < nxt.Price then
		return
	end
	lastAfkUpgradeAt = now
	afkUpgrades += 1
	pcall(function()
		AfkUpgrade:FireServer(level + 1)
	end)
end

-- Gun shop ------------------------------------------------------------------

local function nextGunToBuy()
	if not GunShop then
		return nil
	end
	local owned = GunShop.owned(LocalPlayer)
	local money = tonumber(LocalPlayer:GetAttribute("Money")) or 0
	local best, bestOrder = nil, -1
	for _, row in ipairs(GunShop.Guns) do
		local entry = GunShop.ById[row[1]]
		if entry and not owned[entry.Id] and GunShop.onSale(entry) then
			local price = GunShop.price(LocalPlayer, entry)
			if price <= money and entry.Order > bestOrder then
				best, bestOrder = entry, entry.Order
			end
		end
	end
	return best
end

local function runGunErrand(now)
	local wantBuy = Settings.AutoBuyGun and nextGunToBuy() or nil
	if wantBuy and now < gunBuyBackoffUntil then
		wantBuy = nil
	end
	local wantEquipId = nil
	if Settings.AutoEquipGun and GunShop and now >= gunEquipBackoffUntil then
		local best = GunShop.best(LocalPlayer)
		local gunId = tonumber(LocalPlayer:GetAttribute("GunId")) or 0
		if best and best.Id ~= gunId then
			wantEquipId = best.Id
		end
	end
	if not wantBuy and not wantEquipId then
		return false
	end
	local pad = getGunShopPad()
	local ch = LocalPlayer.Character
	if not pad or not ch then
		return true
	end
	if not nearPart(pad, 12) then
		if now - lastShopTeleportAt >= 0.8 then
			lastShopTeleportAt = now
			-- Let the server see the new position before firing the shop remote.
			shopActionAt = now + 0.55
			pcall(function()
				ch:PivotTo(CFrame.new(pad.Position.X, pad.Position.Y + 3.2, pad.Position.Z))
			end)
		end
		return true
	end
	if now < shopActionAt then
		return true
	end
	if wantBuy then
		shopActionAt = now + 0.7
		lastGunAction = "buy"
		gunBuys += 1
		pcall(function()
			GunShopBuy:FireServer(wantBuy.Id)
		end)
	elseif wantEquipId then
		shopActionAt = now + 0.7
		lastGunAction = "equip"
		gunEquips += 1
		pcall(function()
			GunShopEquip:FireServer(wantEquipId)
		end)
	end
	return true
end

-- Upgrades and rewards ------------------------------------------------------

local function getFarmPlot()
	local farms = workspace:FindFirstChild("Farms")
	if not farms then
		return nil
	end
	for _, f in ipairs(farms:GetChildren()) do
		if f:GetAttribute("Owner") == LocalPlayer.UserId then
			return f
		end
	end
	return nil
end

local function runAutoFarmUpgrade(now)
	if now - lastFarmUpgradeAt < 1.5 then
		return
	end
	local plot = getFarmPlot()
	if not plot or not FarmMod then
		return
	end
	local lvl = tonumber(plot:GetAttribute("Level")) or 1
	local maxLvl = tonumber(plot:GetAttribute("MaxLevel")) or 1
	if lvl >= maxLvl then
		return
	end
	local price = FarmMod.Prices[lvl + 1]
	if type(price) ~= "number" then
		return
	end
	local money = tonumber(LocalPlayer:GetAttribute("Money")) or 0
	if money < price then
		return
	end
	lastFarmUpgradeAt = now
	farmUpgrades += 1
	pcall(function()
		FarmUpgrade:FireServer()
	end)
end

local function runAutoFreeChest(now)
	if LocalPlayer:GetAttribute("FreeChestClaimed") == true then
		freeChest.state = "claimed"
		return
	end
	if freeChest.state == "needjoin" then
		-- The server only answers "join" until the player is in the community group.
		-- If they joined, retry; otherwise keep the join prompt to once per 5 minutes.
		if now >= freeChest.groupCheckAt then
			freeChest.groupCheckAt = now + 10
			local inGroup = false
			pcall(function()
				inGroup = LocalPlayer:IsInGroup(943135088) == true
			end)
			if inGroup then
				freeChest.state = "unknown"
				freeChest.lastTryAt = -1e9
			end
		end
		if freeChest.state == "needjoin" and now - freeChest.lastTryAt < 300 then
			return
		end
	elseif now - freeChest.lastTryAt < 5 then
		return
	end
	freeChest.lastTryAt = now
	freeChest.attempts += 1
	pcall(function()
		FreeChestClaim:FireServer()
	end)
end

local function runAutoOffline(now)
	if offline.ready then
		if now >= offline.nextClaimAt then
			offline.nextClaimAt = now + 5
			pcall(function()
				OfflineEarnings:FireServer("claim")
			end)
		end
	elseif now >= offline.nextAskAt then
		offline.nextAskAt = now + 30
		pcall(function()
			OfflineEarnings:FireServer("ask")
		end)
	end
end

local function decodePass()
	local raw = LocalPlayer:GetAttribute("ChristmasPass")
	if type(raw) ~= "string" or raw == "" then
		return nil
	end
	if raw == passCache.raw and passCache.data then
		return passCache.data
	end
	local ok, data = pcall(HttpService.JSONDecode, HttpService, raw)
	if ok and type(data) == "table" then
		passCache = { raw = raw, data = data }
		return data
	end
	return passCache.data
end

local function slotClaimable(slot)
	if type(slot) ~= "table" or slot.Claimed then
		return false
	end
	return (tonumber(slot.Got) or 0) >= (tonumber(slot.Goal) or 1)
end

local function nextPassClaim(d)
	local xp = tonumber(d.XP) or 0
	local tier = math.clamp(math.floor(xp / 500), 0, 50)
	local freeStr = type(d.Free) == "string" and d.Free or ""
	for i = 1, tier do
		if string.sub(freeStr, i, i) ~= "1" then
			return "Tier", "Free", i, "Tier:Free:" .. i
		end
	end
	local prem = d.Premium == true or d.Plus == true or type(d.Prem) == "string"
	if prem then
		local premStr = type(d.Prem) == "string" and d.Prem or ""
		for i = 1, tier do
			if string.sub(premStr, i, i) ~= "1" then
				return "Tier", "Prem", i, "Tier:Prem:" .. i
			end
		end
	end
	local daily = type(d.Daily) == "table" and d.Daily.Slots or nil
	if type(daily) == "table" then
		for i, slot in ipairs(daily) do
			if slotClaimable(slot) then
				return "Daily", nil, i, "Daily:" .. i
			end
		end
	end
	if type(d.Slots) == "table" then
		for i, slot in ipairs(d.Slots) do
			if slotClaimable(slot) then
				return "Quest", nil, i, "Quest:" .. i
			end
		end
	end
	return nil
end

local function runAutoXmasPass(now)
	local d = decodePass()
	if not d then
		return
	end
	local action, arg, idx, key = nextPassClaim(d)
	if not action then
		passAttempt.key = nil
		passAttempt.tries = 0
		return
	end
	if passAttempt.key ~= key then
		passAttempt.key = key
		passAttempt.tries = 0
		passAttempt.nextAt = 0
	end
	if now < passAttempt.nextAt then
		return
	end
	passAttempt.tries += 1
	passAttempt.nextAt = now + (passAttempt.tries >= 2 and 15 or 0.7)
	passClaims += 1
	if action == "Tier" then
		pcall(function()
			ChristmasPass:FireServer("Tier", arg, idx)
		end)
	elseif action == "Daily" then
		pcall(function()
			ChristmasPass:FireServer("Daily", idx)
		end)
	else
		pcall(function()
			ChristmasPass:FireServer("Quest", idx)
		end)
	end
end

local function runAutoTrails(now)
	if not AnimalIndex then
		return
	end
	if now - trailActionAt < 0.7 then
		return
	end
	if Settings.AutoClaimTrails then
		local ok, claimable = pcall(AnimalIndex.claimable, LocalPlayer)
		if ok and type(claimable) == "table" then
			for _, stage in ipairs(AnimalIndex.stages()) do
				if claimable[stage.Name] and AnimalIndex.Trails[stage.Name] then
					trailActionAt = now
					trailLastKey = "claim:" .. tostring(stage.Name)
					trailClaims += 1
					pcall(function()
						ClaimTrail:FireServer(stage.Name)
					end)
					return
				end
			end
		end
	end
	if Settings.AutoEquipBestTrail then
		local ok, claimed = pcall(AnimalIndex.claimed, LocalPlayer)
		if ok and type(claimed) == "table" then
			local best = nil
			for _, stage in ipairs(AnimalIndex.stages()) do
				if AnimalIndex.Trails[stage.Name] and claimed[stage.Name] then
					best = stage.Name
				end
			end
			local current = LocalPlayer:GetAttribute("EquippedTrail")
			if best and current ~= best then
				trailActionAt = now
				trailLastKey = "equip:" .. tostring(best)
				trailEquips += 1
				pcall(function()
					EquipTrail:FireServer(best)
				end)
			end
		end
	end
end


-- Auralis UI library (embedded) --------------------------------------------
local AxiomUI = (function()
--[[
    Auralis Ui  v3.2.0  by zGoz  -  one shared UI library for every script in the hub
    Flat dark layout, same look in every game, PC + mobile
    (the window fits the screen, sidebar turns into icons, columns stack, "toggle ui" button on touch).

    QUICK START
        local UI = loadstring(game:HttpGet("YOUR_RAW_URL/Auralis.lua"))()

        local Win = UI:CreateWindow({
            Name       = "Auralis",            -- logo, accent coloured + underlined
            Suffix     = "Ui",                -- logo, white
            Subtitle   = "Script Hub",        -- shown on Home
            Author     = "zgoz",              -- footer, right side ("by zgoz")
            Version    = "3.2.0",
            Theme      = "Lavender",          -- Lavender | Azure | Mint | Rose | Amber | Crimson | Violet | Teal | Mono | Daylight
            ToggleKey  = Enum.KeyCode.RightShift,
            ConfigName = "Auralis",            -- file: AuralisUi/Auralis.json
            GameInfo   = nil,                 -- footer, left side (default: the game's name)
            Scale      = nil,                 -- 0.75 on PC, 0.85 on mobile
            Home       = true,                -- built-in Home tab
            Settings   = true,                -- built-in Settings tab
            Watermark  = false,               -- small fps / ping bar
            Changelog  = { { Version = "3.2.0", Notes = { "New look" } } },
            Links      = { { Name = "Discord", Url = "https://discord.gg/xxxx" } },
            QuickActions = { { Name = "Do thing", Callback = function() end } },
        })

        Win:AddCategory("Game")                       -- optional sidebar heading
        local Main = Win:AddTab("Main", "◆")          -- icon: a glyph, or "rbxassetid://123"
        local Farm = Main:AddSection("Farming")       -- or { Name = "Farming", Side = "Right", Icon = "rbxassetid://..",
                                                      --       Toggle = true, Flag = "FarmOn", Callback = fn }
        Farm:AddToggle({ Name = "Auto Farm", Description = "Runs the loop", Flag = "AutoFarm", Keybind = "F",
            Callback = function(on) end })
        Farm:AddSlider({ Name = "Speed", Min = 1, Max = 100, Default = 25, Suffix = "%", Flag = "Speed" })
        Farm:AddDropdown({ Name = "Target", Options = { "A", "B" }, Default = "A", Flag = "Target" })
        Farm:AddColorPicker({ Name = "Colour", Default = Color3.fromRGB(255, 80, 80), Alpha = true, Flag = "Col" })
        Farm:AddButton({ Name = "Teleport", Callback = function() end })

        local subs = Main:AddSubTabs({ "General", "Advanced" })    -- top-bar pages
        subs[1]:AddSection("Extra"):AddLabel("hello")

        Win:LoadConfig(true)     -- once, AFTER every element exists
        Win:Notify({ Title = "Loaded", Content = "Welcome!", Type = "success" })

    ELEMENTS  AddToggle(Style="Switch"|"Checkbox", Keybind, KeyMode="Hold"|"Toggle"|"Always")
              AddSlider AddStepper AddDropdown(Multi, Searchable) AddButton(Style="Accent"|"Danger")
              AddTextbox AddKeybind AddColorPicker(Alpha) AddProgress AddStat AddTable AddConsole
              AddLabel AddParagraph AddDivider AddThemeGallery
              (any element: Description = "...", Badge = "NEW", Tooltip = "...", Separator = false)
    WINDOW    AddTab AddCategory Notify Log Dialog SetTheme SetAccent SetStatus SetLauncher SetWatermark
              Toggle SetVisible IsOpen SaveConfig LoadConfig ResetConfig Destroy
    VALUES    Auralis.Flags.AutoFarm  -  element:Get()  element:Set(v)
    THEMES    Lavender Azure Mint Rose Amber Crimson Violet Teal Mono Daylight  (they recolour the whole menu)
              UI:AddTheme("Name", { Accent = Color3.fromRGB(...), Shift = {r, g, b}, Palette = { bg = Color3 ... } })

    Right-click a key box to pick Hold / Toggle / Always.
    Callbacks are not fired for Default values, only on change / config load.
]]

local Auralis = { Version = "3.2.0", Flags = {} }

----------------------------------------------------------------------
-- SERVICES / ENV
----------------------------------------------------------------------
local Players          = game:GetService("Players")
local TweenService     = game:GetService("TweenService")
local UserInputService = game:GetService("UserInputService")
local HttpService      = game:GetService("HttpService")
local RunService       = game:GetService("RunService")
local TeleportService  = game:GetService("TeleportService")
local MarketplaceService = game:GetService("MarketplaceService")
local Stats            = game:GetService("Stats")
local LocalPlayer      = Players.LocalPlayer

local env = (getgenv and getgenv()) or _G
if env.__AuralisWindow then pcall(function() env.__AuralisWindow:Destroy() end) end

local isMobile = UserInputService.TouchEnabled and not UserInputService.KeyboardEnabled
local RH = isMobile and 26 or 20          -- row height
local IH = isMobile and 26 or 20          -- control height

----------------------------------------------------------------------
-- PALETTE
----------------------------------------------------------------------
local function rgb(r, g, b) return Color3.fromRGB(r, g, b) end
local C = {
    bg      = rgb(14, 14, 16),
    border  = rgb(23, 23, 29),
    sideLn  = rgb(21, 21, 23),
    line    = rgb(36, 36, 37),
    sec1    = rgb(25, 25, 29),
    sec2    = rgb(22, 22, 24),
    head    = rgb(19, 19, 21),
    control = rgb(33, 33, 35),
    tabOn   = rgb(29, 29, 29),
    text    = rgb(245, 245, 245),
    sub     = rgb(130, 130, 130),
    dim     = rgb(72, 72, 73),
    dim2    = rgb(62, 62, 63),
    keyTxt  = rgb(86, 86, 87),
    hoverTx = rgb(140, 140, 140),
    foot    = rgb(23, 23, 25),
    off     = rgb(58, 58, 62),
    offIn   = rgb(50, 50, 50),
    offKnob = rgb(86, 86, 88),
    boxOff  = rgb(67, 67, 68),
    knob    = rgb(244, 244, 244),
    scroll  = rgb(44, 44, 46),
    good    = rgb(80, 200, 120),
    warn    = rgb(240, 180, 60),
    bad     = rgb(226, 80, 80),
}

local KEYS = { "bg", "border", "sideLn", "line", "sec1", "sec2", "head", "control", "tabOn", "text", "sub", "dim", "dim2",
    "keyTxt", "hoverTx", "foot", "off", "offIn", "offKnob", "boxOff", "knob", "scroll" }
local BASEV = {
    bg = { 14, 14, 16 }, border = { 23, 23, 29 }, sideLn = { 21, 21, 23 }, line = { 36, 36, 37 }, sec1 = { 25, 25, 29 },
    sec2 = { 22, 22, 24 }, head = { 19, 19, 21 }, control = { 33, 33, 35 }, tabOn = { 29, 29, 29 }, text = { 245, 245, 245 },
    sub = { 130, 130, 130 }, dim = { 72, 72, 73 }, dim2 = { 62, 62, 63 }, keyTxt = { 86, 86, 87 }, hoverTx = { 140, 140, 140 },
    foot = { 23, 23, 25 }, off = { 58, 58, 62 }, offIn = { 50, 50, 50 }, offKnob = { 86, 86, 88 }, boxOff = { 67, 67, 68 },
    knob = { 244, 244, 244 }, scroll = { 44, 44, 46 },
}
-- how strongly a theme's colour shift tints each surface (text stays almost neutral)
local WEIGHT = {
    bg = 1, border = 1.2, sideLn = 1, line = 1.4, sec1 = 1.1, sec2 = 1, head = 1, control = 1.3, tabOn = 1.2, text = 0.1, sub = 0.6,
    dim = 1.4, dim2 = 1.3, keyTxt = 1.4, hoverTx = 0.8, foot = 1, off = 1.5, offIn = 1.3, offKnob = 1.5, boxOff = 1.5, knob = 0.1, scroll = 1.4,
}

local THEMES = {
    Lavender = { Accent = rgb(155, 150, 219), Shift = { 0, 0, 0 } },
    Azure    = { Accent = rgb(0, 162, 255),   Shift = { -3, 2, 7 } },
    Mint     = { Accent = rgb(52, 211, 153),  Shift = { -3, 5, 1 } },
    Rose     = { Accent = rgb(244, 63, 120),  Shift = { 6, -2, 2 } },
    Amber    = { Accent = rgb(249, 160, 40),  Shift = { 6, 3, -4 } },
    Crimson  = { Accent = rgb(239, 68, 68),   Shift = { 7, -1, -1 } },
    Violet   = { Accent = rgb(139, 92, 246),  Shift = { 2, -2, 8 } },
    Teal     = { Accent = rgb(20, 184, 166),  Shift = { -4, 4, 4 } },
    Mono     = { Accent = rgb(226, 232, 240), Shift = { 0, 0, 0 } },
    Daylight = { Accent = rgb(79, 70, 229), Palette = {
        bg = { 240, 241, 245 }, border = { 214, 216, 224 }, sideLn = { 222, 224, 231 }, line = { 215, 217, 225 }, sec1 = { 222, 224, 232 },
        sec2 = { 247, 248, 251 }, head = { 236, 238, 244 }, control = { 228, 230, 238 }, tabOn = { 226, 228, 236 }, text = { 28, 30, 40 },
        sub = { 95, 100, 115 }, dim = { 130, 135, 150 }, dim2 = { 150, 154, 168 }, keyTxt = { 110, 115, 130 }, hoverTx = { 80, 85, 100 },
        foot = { 232, 234, 240 }, off = { 190, 194, 206 }, offIn = { 205, 208, 218 }, offKnob = { 150, 155, 170 }, boxOff = { 178, 182, 196 },
        knob = { 255, 255, 255 }, scroll = { 190, 194, 206 } } },
}
local THEME_ORDER = { "Lavender", "Azure", "Mint", "Rose", "Amber", "Crimson", "Violet", "Teal", "Mono", "Daylight" }
Auralis.Themes = THEMES

local function clamp255(v) return math.max(0, math.min(255, math.floor(v + 0.5))) end

-- builds the full palette of a theme: { key = {r, g, b} }, every key a unique colour
local function makePalette(theme)
    local pal, shift = {}, theme.Shift or { 0, 0, 0 }
    for _, k in ipairs(KEYS) do
        local given = theme.Palette and theme.Palette[k]
        if typeof(given) == "Color3" then
            pal[k] = { clamp255(given.R * 255), clamp255(given.G * 255), clamp255(given.B * 255) }
        elseif given then
            pal[k] = { given[1], given[2], given[3] }
        else
            local b, w = BASEV[k], WEIGHT[k] or 1
            pal[k] = { clamp255(b[1] + shift[1] * w), clamp255(b[2] + shift[2] * w), clamp255(b[3] + shift[3] * w) }
        end
    end
    local seen = {}
    for _, k in ipairs(KEYS) do
        local c = pal[k]
        local step = (c[3] < 255) and 1 or -1
        local id = c[1] * 65536 + c[2] * 256 + c[3]
        while seen[id] do c[3] = c[3] + step; id = c[1] * 65536 + c[2] * 256 + c[3] end
        seen[id] = true
    end
    return pal
end

function Auralis:AddTheme(name, theme)
    if type(name) ~= "string" or type(theme) ~= "table" then return end
    local acc = theme.Accent or theme.accent
    if typeof(acc) ~= "Color3" then return end
    if not THEMES[name] then table.insert(THEME_ORDER, name) end
    THEMES[name] = { Accent = acc, Shift = theme.Shift, Palette = theme.Palette }
end

local ASSET = {
    shadow   = "rbxassetid://112971167999062",
    tick     = "rbxassetid://111862698467575",
}

----------------------------------------------------------------------
-- FONTS  (Inter if the executor can fetch it, otherwise Gotham)
----------------------------------------------------------------------
local fonts = {
    reg  = Font.new("rbxasset://fonts/families/GothamSSm.json", Enum.FontWeight.Medium, Enum.FontStyle.Normal),
    semi = Font.new("rbxasset://fonts/families/GothamSSm.json", Enum.FontWeight.SemiBold, Enum.FontStyle.Normal),
}

local function tryInter()
    if not (writefile and readfile and isfile and getcustomasset and makefolder) then return end
    pcall(function() if not isfolder("AuralisUi") then makefolder("AuralisUi") end end)
    pcall(function() if not isfolder("AuralisUi/fonts") then makefolder("AuralisUi/fonts") end end)
    local base = "https://github.com/i77lhm/storage/raw/refs/heads/main/fonts/"
    local function register(label, file)
        local ttf = "AuralisUi/fonts/" .. file
        if not isfile(ttf) then writefile(ttf, game:HttpGet(base .. file)) end
        local json = "AuralisUi/fonts/" .. label .. ".font"
        writefile(json, HttpService:JSONEncode({
            name = label,
            faces = { { name = "Normal", weight = 400, style = "Normal", assetId = getcustomasset(ttf) } },
        }))
        return Font.new(getcustomasset(json), Enum.FontWeight.Regular, Enum.FontStyle.Normal)
    end
    local ok, a, b = pcall(function()
        return register("ZMedium", "Inter_28pt-Medium.ttf"), register("ZSemiBold", "Inter_28pt-SemiBold.ttf")
    end)
    if ok and a and b then fonts.reg, fonts.semi = a, b end
end

----------------------------------------------------------------------
-- SMALL HELPERS
----------------------------------------------------------------------
local function opt(o, ...)
    for i = 1, select("#", ...) do
        local v = o[select(i, ...)]
        if v ~= nil then return v end
    end
    return nil
end

local function fire(cb, ...)
    if type(cb) ~= "function" then return end
    local ok, err = pcall(cb, ...)
    if not ok then warn("[Auralis] callback error: " .. tostring(err)) end
end

local GUIOBJ = { Frame = true, TextButton = true, TextLabel = true, ImageLabel = true, ScrollingFrame = true,
    TextBox = true, CanvasGroup = true, ImageButton = true }

-- every palette-coloured instance is remembered (weakly) so a theme change can recolour the whole menu
local themed = setmetatable({}, { __mode = "k" })
local CLASSPROPS = {
    Frame = { "BackgroundColor3" }, CanvasGroup = { "BackgroundColor3" },
    TextLabel = { "BackgroundColor3", "TextColor3" }, TextButton = { "BackgroundColor3", "TextColor3" },
    TextBox = { "BackgroundColor3", "TextColor3", "PlaceholderColor3" },
    ImageLabel = { "BackgroundColor3", "ImageColor3" }, ImageButton = { "BackgroundColor3", "ImageColor3" },
    ScrollingFrame = { "BackgroundColor3", "ScrollBarImageColor3" }, UIStroke = { "Color" },
}

local function new(class, props, skipTheme)
    local inst = Instance.new(class)
    if not skipTheme and CLASSPROPS[class] then themed[inst] = class end
    if GUIOBJ[class] then inst.BorderSizePixel = 0 end
    for k, v in pairs(props) do
        if k ~= "Parent" then inst[k] = v end
    end
    if props.Parent then inst.Parent = props.Parent end
    return inst
end

local function colorId(c) return math.floor(c.R * 255 + 0.5) * 65536 + math.floor(c.G * 255 + 0.5) * 256 + math.floor(c.B * 255 + 0.5) end

-- switches C to a theme's palette and recolours everything that was built with the old one
local function applyPaletteFor(theme)
    local pal = makePalette(theme)
    local map = {}
    for _, k in ipairs(KEYS) do
        local nc = Color3.fromRGB(pal[k][1], pal[k][2], pal[k][3])
        map[colorId(C[k])] = nc
        C[k] = nc
    end
    for inst, class in pairs(themed) do
        for _, prop in ipairs(CLASSPROPS[class]) do
            pcall(function()
                local nc = map[colorId(inst[prop])]
                if nc then inst[prop] = nc end
            end)
        end
    end
end

local function tw(inst, props, t, style)
    pcall(function()
        TweenService:Create(inst, TweenInfo.new(t or 0.25, style or Enum.EasingStyle.Quint, Enum.EasingDirection.Out), props):Play()
    end)
end

local function corner(inst, r)
    return new("UICorner", { Parent = inst, CornerRadius = UDim.new(0, r) })
end
local function stroke(inst, color, thick)
    return new("UIStroke", { Parent = inst, Color = color, Thickness = thick or 1, ApplyStrokeMode = Enum.ApplyStrokeMode.Border })
end
local function pad(inst, l, t, r, b)
    return new("UIPadding", { Parent = inst, PaddingLeft = UDim.new(0, l or 0), PaddingTop = UDim.new(0, t or 0),
        PaddingRight = UDim.new(0, r or 0), PaddingBottom = UDim.new(0, b or 0) })
end
local function vlist(inst, gap)
    return new("UIListLayout", { Parent = inst, Padding = UDim.new(0, gap or 0), SortOrder = Enum.SortOrder.LayoutOrder })
end
local function hlist(inst, gap)
    return new("UIListLayout", { Parent = inst, Padding = UDim.new(0, gap or 0), SortOrder = Enum.SortOrder.LayoutOrder,
        FillDirection = Enum.FillDirection.Horizontal })
end

local function lbl(parent, text, size, color, semi, extra)
    local p = {
        Parent = parent, BackgroundTransparency = 1, Text = text or "", TextSize = size or 16,
        TextColor3 = color or C.text, FontFace = semi and fonts.semi or fonts.reg,
        TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Center,
    }
    if extra then for k, v in pairs(extra) do p[k] = v end end
    return new("TextLabel", p)
end

local function randName(n)
    local s = {}
    for i = 1, n do s[i] = string.char(math.random(97, 122)) end
    return table.concat(s)
end

local function mountGui(gui)
    pcall(function() if syn and syn.protect_gui then syn.protect_gui(gui) end end)
    gui.Parent = LocalPlayer:WaitForChild("PlayerGui")
end

local function round(v, step, min)
    step = step or 1
    min = min or 0
    local r = math.floor((v - min) / step + 0.5) * step + min
    return tonumber(string.format("%.6f", r))
end

local function fmtNum(v) return string.format("%g", v) end

local function fmtTime(sec)
    sec = math.floor(sec)
    local h, m, s = math.floor(sec / 3600), math.floor(sec / 60) % 60, sec % 60
    if h > 0 then return string.format("%dh %02dm", h, m) end
    return string.format("%dm %02ds", m, s)
end

local function keyFromName(name)
    if typeof(name) == "EnumItem" then return name end
    if type(name) ~= "string" then return nil end
    local ok, k = pcall(function() return Enum.KeyCode[name] end)
    if ok then return k end
    return nil
end

local KEYSHORT = {
    LeftShift = "LSHIFT", RightShift = "RSHIFT", LeftControl = "LCTRL", RightControl = "RCTRL", LeftAlt = "LALT", RightAlt = "RALT",
    Backspace = "BKSP", Return = "ENTER", Escape = "ESC", Space = "SPACE", Delete = "DEL", Insert = "INS",
    PageUp = "PGUP", PageDown = "PGDN", Backquote = "`", Minus = "-", Equals = "=",
}
local function keyText(k)
    if not k then return "NONE" end
    return KEYSHORT[k.Name] or string.upper(tostring(k.Name))
end

local function setClip(text)
    if setclipboard then pcall(setclipboard, text) elseif toclipboard then pcall(toclipboard, text) end
end

local function isPress(i)
    return i.UserInputType == Enum.UserInputType.MouseButton1 or i.UserInputType == Enum.UserInputType.Touch
end
local function isMove(i)
    return i.UserInputType == Enum.UserInputType.MouseMovement or i.UserInputType == Enum.UserInputType.Touch
end

----------------------------------------------------------------------
-- CLASSES
----------------------------------------------------------------------
local Window, Tab, Section = {}, {}, {}
Window.__index = Window
Tab.__index = Tab
Section.__index = Section

local ELEMENTS = { "AddLabel", "AddParagraph", "AddDivider", "AddButton", "AddToggle", "AddSlider", "AddStepper",
    "AddDropdown", "AddTextbox", "AddKeybind", "AddColorPicker", "AddProgress", "AddStat", "AddTable", "AddConsole",
    "AddThemeGallery" }

----------------------------------------------------------------------
-- WINDOW
----------------------------------------------------------------------
function Auralis:CreateWindow(opts)
    opts = opts or {}
    pcall(tryInter)

    local W = setmetatable({}, Window)
    W._reg, W._regOrder, W._binds, W._accentHooks, W._conns = {}, {}, {}, {}, {}
    W._tabs, W._pages, W._autoId, W._t0 = {}, {}, 0, os.clock()
    W._isOpen = true
    W._ui = { notify = true, launcher = isMobile, scale = opts.Scale or (isMobile and 0.85 or 0.75), watermark = opts.Watermark and true or false }

    local name       = opts.Name or "Auralis"
    local suffix     = opts.Suffix or "Ui"
    local subtitle   = opts.Subtitle or ""
    local version    = opts.Version or Auralis.Version
    local gameInfo   = opts.GameInfo
    local toggleKey  = opts.ToggleKey or Enum.KeyCode.RightShift
    local configName = opts.ConfigName
    local autoSave   = opts.AutoSave ~= false
    W._name = name

    -- accent -----------------------------------------------------------
    local themeName = THEMES[opts.Theme or "Lavender"] and (opts.Theme or "Lavender") or "Lavender"
    applyPaletteFor(THEMES[themeName])
    local accent = THEMES[themeName].Accent
    if typeof(opts.Accent) == "Color3" then accent = opts.Accent end
    W._accent = accent
    W._theme = themeName

    local function connect(sig, fn)
        local c = sig:Connect(fn)
        table.insert(W._conns, c)
        return c
    end
    W._connect = connect

    function W:_bindAccent(inst, prop)
        inst[prop] = self._accent
        table.insert(self._accentHooks, function(c) inst[prop] = c end)
    end
    function W:_onAccent(fn) table.insert(self._accentHooks, fn) end
    function W:SetAccent(c)
        if typeof(c) ~= "Color3" then return end
        self._accent = c
        for _, h in ipairs(self._accentHooks) do pcall(h, c) end
    end
    function W:SetTheme(n)
        local t = THEMES[n]
        if not t then return end
        self._theme = n
        applyPaletteFor(t)
        self:SetAccent(t.Accent)
        if self._accentPicker then pcall(function() self._accentPicker:Set(t.Accent, true) end) end
        if self._themeDD then pcall(function() self._themeDD:Set(n, true) end) end
        if self._updateFooter then self:_updateFooter() end
        if self._updateGallery then self:_updateGallery() end
    end

    -- gui roots --------------------------------------------------------
    local gui = new("ScreenGui", { Name = randName(10), ResetOnSpawn = false, IgnoreGuiInset = true,
        ZIndexBehavior = Enum.ZIndexBehavior.Sibling, DisplayOrder = 999 })
    mountGui(gui)
    W._gui = gui

    local cam = workspace.CurrentCamera
    local vp = cam and cam.ViewportSize or Vector2.new(1280, 720)

    local baseW, baseH = opts.Width or 700, opts.Height or 565
    local winW, winH = baseW, baseH
    local MINW, MINH = 440, 320
    local compact = false
    local stacked = false
    local sbW = 196

    local function fitScale()
        local s = W._ui.scale
        if not isMobile then
            local fit = math.min((vp.X - 20) / winW, (vp.Y - 20) / winH)
            if fit < s then s = math.max(fit, 0.4) end
        end
        return s
    end

    local holder = new("Frame", { Parent = gui, BackgroundTransparency = 1, AnchorPoint = Vector2.new(0.5, 0.5),
        Position = UDim2.new(0.5, 0, 0.5, 0), Size = UDim2.fromOffset(winW, winH) })

    -- soft shadow (sits behind the window)
    local shadow = new("ImageLabel", { Parent = holder, BackgroundTransparency = 1, Image = ASSET.shadow, ImageColor3 = rgb(0, 0, 0),
        ScaleType = Enum.ScaleType.Slice, SliceCenter = Rect.new(Vector2.new(112, 112), Vector2.new(147, 147)), SliceScale = 0.75,
        AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.new(0.5, 0, 0.5, 0), Size = UDim2.new(1, 75, 1, 75), ZIndex = 1 })

    local main = new("Frame", { Parent = holder, BackgroundColor3 = C.bg, Size = UDim2.fromOffset(winW, winH), ZIndex = 2 })
    corner(main, 10)
    stroke(main, C.border, 1)
    local uiScale = new("UIScale", { Parent = main, Scale = 1 })
    W._main = main

    local function applySize(w, h)
        local s = W._ui.scale
        if isMobile then
            w = math.min(baseW, (vp.X - 20) / s)
            h = math.min(baseH, (vp.Y - 20) / s)
        end
        winW, winH = w, h
        s = fitScale()
        uiScale.Scale = s
        main.Size = UDim2.fromOffset(w, h)
        holder.Size = UDim2.fromOffset(w * s, h * s)
        shadow.Size = UDim2.new(1, 75 * s, 1, 75 * s)
    end

    -- sidebar ----------------------------------------------------------
    local side = new("Frame", { Parent = main, BackgroundTransparency = 1, Size = UDim2.new(0, sbW, 1, -25) })
    new("Frame", { Parent = side, BackgroundColor3 = C.sideLn, AnchorPoint = Vector2.new(1, 0), Position = UDim2.new(1, 0, 0, 0), Size = UDim2.new(0, 1, 1, 0) })

    local logo = new("Frame", { Parent = side, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 70) })
    local logoRow = new("Frame", { Parent = logo, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 1, 0) })
    new("UIListLayout", { Parent = logoRow, FillDirection = Enum.FillDirection.Horizontal,
        HorizontalAlignment = Enum.HorizontalAlignment.Center, VerticalAlignment = Enum.VerticalAlignment.Center,
        SortOrder = Enum.SortOrder.LayoutOrder })
    local logoA = lbl(logoRow, "<u>" .. name .. "</u>", 30, accent, true, { AutomaticSize = Enum.AutomaticSize.X, Size = UDim2.new(0, 0, 0, 40),
        LayoutOrder = 1, RichText = true })
    W:_bindAccent(logoA, "TextColor3")
    local logoB = lbl(logoRow, suffix, 30, C.text, true, { AutomaticSize = Enum.AutomaticSize.X, Size = UDim2.new(0, 0, 0, 40), LayoutOrder = 2 })

    local tabHolder = new("ScrollingFrame", { Parent = side, BackgroundTransparency = 1, Position = UDim2.new(0, 0, 0, 60),
        Size = UDim2.new(1, 0, 1, -60), ScrollBarThickness = 0, CanvasSize = UDim2.new(0, 0, 0, 0),
        AutomaticCanvasSize = Enum.AutomaticSize.Y, ScrollingDirection = Enum.ScrollingDirection.Y })
    vlist(tabHolder, 5)
    pad(tabHolder, 10, 16, 11, 36)

    -- top bar / content -----------------------------------------------
    local topBar = new("Frame", { Parent = main, BackgroundTransparency = 1, Position = UDim2.new(0, sbW, 0, 0), Size = UDim2.new(1, -sbW, 0, 56) })
    new("Frame", { Parent = topBar, BackgroundColor3 = C.sideLn, AnchorPoint = Vector2.new(0, 1), Position = UDim2.new(0, 0, 1, 0), Size = UDim2.new(1, 0, 0, 1) })
    local content = new("Frame", { Parent = main, BackgroundTransparency = 1, ClipsDescendants = true,
        Position = UDim2.new(0, sbW, 0, 56), Size = UDim2.new(1, -sbW, 1, -81) })
    -- page-change fade (covers the content for 0.4s then clears)
    local fade = new("Frame", { Parent = content, BackgroundColor3 = C.bg, Size = UDim2.new(1, 0, 1, 0), ZIndex = 30, Visible = false, BackgroundTransparency = 1 })
    local fadeToken = 0
    local function playFade()
        fadeToken = fadeToken + 1
        local mine = fadeToken
        fade.Visible = true
        fade.BackgroundTransparency = 0
        tw(fade, { BackgroundTransparency = 1 }, 0.4, Enum.EasingStyle.Quad)
        task.delay(0.42, function() if mine == fadeToken then fade.Visible = false end end)
    end

    -- footer -----------------------------------------------------------
    local footer = new("Frame", { Parent = main, BackgroundColor3 = C.foot, AnchorPoint = Vector2.new(0, 1),
        Position = UDim2.new(0, 0, 1, 0), Size = UDim2.new(1, 0, 0, 25) })
    corner(footer, 10)
    new("Frame", { Parent = footer, BackgroundColor3 = C.foot, Size = UDim2.new(1, 0, 0, 8) })
    local statusL = lbl(footer, gameInfo or "", 14, C.dim, true, { AnchorPoint = Vector2.new(0, 0.5),
        Position = UDim2.new(0, 10, 0.5, -1), Size = UDim2.new(0.6, 0, 1, 0), TextTruncate = Enum.TextTruncate.AtEnd })
    local author = opts.Author or "zgoz"
    local verL = lbl(footer, "", 14, accent, true, { AnchorPoint = Vector2.new(1, 0.5), RichText = true,
        Position = UDim2.new(1, isMobile and -10 or -26, 0.5, -1), Size = UDim2.new(0.4, 0, 1, 0), TextXAlignment = Enum.TextXAlignment.Right })
    W:_bindAccent(verL, "TextColor3")
    function W:_updateFooter()
        local d = string.format("rgb(%d,%d,%d)", math.floor(C.dim.R * 255 + 0.5), math.floor(C.dim.G * 255 + 0.5), math.floor(C.dim.B * 255 + 0.5))
        verL.Text = '<font color="' .. d .. '">v' .. tostring(version) .. ", </font>" .. string.lower(name .. suffix) ..
            ' <font color="' .. d .. '">by</font> ' .. author
    end
    W:_updateFooter()
    function W:SetStatus(text) statusL.Text = tostring(text or "") end
    if not gameInfo then
        W:SetStatus("Place " .. tostring(game.PlaceId))
        task.spawn(function()
            local ok, info = pcall(function() return MarketplaceService:GetProductInfo(game.PlaceId) end)
            if ok and type(info) == "table" and info.Name and not gameInfo then W:SetStatus(info.Name) end
        end)
    end

    local grip = new("TextButton", { Parent = main, BackgroundTransparency = 1, Text = "◢", TextSize = 12, TextColor3 = C.dim2,
        FontFace = fonts.reg, AnchorPoint = Vector2.new(1, 1), Position = UDim2.new(1, -5, 1, -3), Size = UDim2.fromOffset(18, 18), ZIndex = 6 })
    grip.Visible = not isMobile

    -- layout for compact / wide ---------------------------------------
    local function layoutPage(page)
        if not page then return end
        if stacked then
            page.lay.FillDirection = Enum.FillDirection.Vertical
            page.left.Size = UDim2.new(1, 0, 0, 0)
            page.right.Size = UDim2.new(1, 0, 0, 0)
            for _, s in ipairs(page.sections) do s._outline.Parent = page.left end
            page.right.Visible = false
        else
            page.lay.FillDirection = Enum.FillDirection.Horizontal
            page.left.Size = UDim2.new(0.5, -5, 0, 0)
            page.right.Size = UDim2.new(0.5, -5, 0, 0)
            for _, s in ipairs(page.sections) do s._outline.Parent = (s._side == "Right") and page.right or page.left end
            page.right.Visible = true
        end
    end

    local function applyCompact()
        local c = winW < 580
        -- columns stay side by side (split page) unless the window is really narrow
        local st = winW < 470
        if c == compact and st == stacked and W._laidOut then return end
        compact = c
        stacked = st
        W._laidOut = true
        sbW = c and 58 or 196
        side.Size = UDim2.new(0, sbW, 1, -25)
        topBar.Position = UDim2.new(0, sbW, 0, 0)
        topBar.Size = UDim2.new(1, -sbW, 0, 56)
        content.Position = UDim2.new(0, sbW, 0, 56)
        content.Size = UDim2.new(1, -sbW, 1, -81)
        logoA.Text = c and ("<u>" .. string.sub(name, 1, 1) .. "</u>") or ("<u>" .. name .. "</u>")
        logoB.Visible = not c
        logoA.TextSize = c and 26 or 30
        for _, t in ipairs(W._tabs) do if t._applyCompact then t._applyCompact(c) end end
        for _, p in ipairs(W._pages) do layoutPage(p) end
    end
    W._isCompact = function() return compact end
    W._isStacked = function() return stacked end

    function W:_newPage()
        local scroll = new("ScrollingFrame", { Parent = content, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 1, 0),
            ScrollBarThickness = 2, ScrollBarImageColor3 = C.scroll, CanvasSize = UDim2.new(0, 0, 0, 0),
            AutomaticCanvasSize = Enum.AutomaticSize.Y, ScrollingDirection = Enum.ScrollingDirection.Y,
            Visible = false, Active = true })
        local box = new("Frame", { Parent = scroll, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y })
        pad(box, 10, 10, 12, 14)
        local lay = new("UIListLayout", { Parent = box, Padding = UDim.new(0, 10), SortOrder = Enum.SortOrder.LayoutOrder,
            FillDirection = Enum.FillDirection.Horizontal, VerticalAlignment = Enum.VerticalAlignment.Top })
        local function col(order)
            local f = new("Frame", { Parent = box, BackgroundTransparency = 1, LayoutOrder = order, Size = UDim2.new(0.5, -5, 0, 0), AutomaticSize = Enum.AutomaticSize.Y })
            vlist(f, 10)
            return f
        end
        local page = { scroll = scroll, left = col(1), right = col(2), lay = lay, sections = {}, nl = 0, nr = 0 }
        table.insert(self._pages, page)
        layoutPage(page)
        return page
    end

    -- dragging ---------------------------------------------------------
    local function dragHelper(target, onStart, onMove, onEnd)
        local active = false
        connect(target.InputBegan, function(i)
            if isPress(i) then
                active = true
                if onStart then onStart(i) end
                if onMove then onMove(i) end
            end
        end)
        connect(UserInputService.InputChanged, function(i)
            if active and isMove(i) and onMove then onMove(i) end
        end)
        connect(UserInputService.InputEnded, function(i)
            if active and isPress(i) then
                active = false
                if onEnd then onEnd(i) end
            end
        end)
    end
    W._drag = dragHelper

    local function windowDrag(target)
        local startPos, startMouse
        dragHelper(target, function(i)
            startPos = holder.Position
            startMouse = i.Position
        end, function(i)
            if not startMouse then return end
            local d = i.Position - startMouse
            holder.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X, startPos.Y.Scale, startPos.Y.Offset + d.Y)
        end)
    end
    windowDrag(logo)
    windowDrag(topBar)

    do -- resize (desktop)
        local sw, sh, sm
        dragHelper(grip, function(i) sw, sh, sm = winW, winH, i.Position end, function(i)
            if not sm then return end
            local s = uiScale.Scale
            local d = i.Position - sm
            applySize(math.clamp(sw + d.X / s, MINW, 1400), math.clamp(sh + d.Y / s, MINH, 1000))
            applyCompact()
        end)
    end

    -- popups (dropdown / colour picker / key mode) --------------------
    function W:_closePopup()
        if self._popup then
            local p = self._popup
            self._popup = nil
            pcall(function() p.frame:Destroy() end)
            pcall(function() p.blocker:Destroy() end)
            if p.onClose then pcall(p.onClose) end
        end
    end
    -- outer frame (25,25,29) + inner panel (22,22,24) inset 1px, like the section cards
    function W:_openPopup(anchor, width, height, build, onClose, alignLeft)
        self:_closePopup()
        local s = uiScale.Scale
        local blocker = new("TextButton", { Parent = main, BackgroundTransparency = 1, Text = "", Size = UDim2.new(1, 0, 1, 0), ZIndex = 99, AutoButtonColor = false })
        local frame = new("Frame", { Parent = main, BackgroundColor3 = C.sec1, Size = UDim2.fromOffset(width, height), ZIndex = 100 })
        corner(frame, 4)
        local inner = new("Frame", { Parent = frame, BackgroundColor3 = C.sec2, Position = UDim2.fromOffset(1, 1), Size = UDim2.new(1, -2, 1, -2), ZIndex = 100 })
        corner(inner, 6)
        local ax = (anchor.AbsolutePosition.X - main.AbsolutePosition.X) / s
        local ay = (anchor.AbsolutePosition.Y - main.AbsolutePosition.Y) / s
        local ah = anchor.AbsoluteSize.Y / s
        local aw = anchor.AbsoluteSize.X / s
        local x = alignLeft and ax or (ax + aw - width)
        if x < 6 then x = 6 end
        if x + width > winW - 6 then x = winW - 6 - width end
        local y = ay + ah + 4
        if y + height > winH - 30 then y = ay - height - 4 end
        if y < 6 then y = 6 end
        frame.Position = UDim2.fromOffset(x, y + 14)
        tw(frame, { Position = UDim2.fromOffset(x, y) }, 0.25, Enum.EasingStyle.Quad)
        blocker.MouseButton1Click:Connect(function() self:_closePopup() end)
        self._popup = { frame = frame, blocker = blocker, onClose = onClose }
        build(inner)
        return inner
    end

    -- tooltip ----------------------------------------------------------
    local tip = new("TextLabel", { Parent = gui, BackgroundColor3 = C.bg, Visible = false, ZIndex = 200, AutomaticSize = Enum.AutomaticSize.XY,
        Text = "", TextSize = 14, TextColor3 = C.text, FontFace = fonts.reg, Size = UDim2.fromOffset(0, 0) })
    corner(tip, 3)
    stroke(tip, C.border, 1)
    pad(tip, 7, 4, 7, 4)
    local tipToken = 0
    function W:_tooltip(target, text)
        if isMobile or not text then return end
        connect(target.MouseEnter, function()
            tipToken = tipToken + 1
            local mine = tipToken
            task.delay(0.45, function()
                if mine ~= tipToken then return end
                local m = UserInputService:GetMouseLocation()
                tip.Text = text
                tip.Position = UDim2.fromOffset(m.X + 14, m.Y + 6)
                tip.Visible = true
            end)
        end)
        connect(target.MouseLeave, function()
            tipToken = tipToken + 1
            tip.Visible = false
        end)
    end

    -- flags / config ---------------------------------------------------
    function W:_flagId()
        self._autoId = self._autoId + 1
        return "_flag" .. self._autoId
    end

    local saveToken = 0
    local function configPath()
        if not configName then return nil end
        local n = configName
        if opts.ConfigPerGame then n = n .. "_" .. tostring(game.PlaceId) end
        return "AuralisUi/" .. n .. ".json"
    end
    local function scheduleSave()
        if not (autoSave and configName and W._loaded) then return end
        saveToken = saveToken + 1
        local mine = saveToken
        task.delay(1.5, function() if mine == saveToken then W:SaveConfig(true) end end)
    end

    function W:_register(flag, getter, setter, default)
        if not self._reg[flag] then table.insert(self._regOrder, flag) end
        self._reg[flag] = { get = getter, set = setter, default = default }
        Auralis.Flags[flag] = getter()
    end
    function W:_changed(flag, value)
        Auralis.Flags[flag] = value
        scheduleSave()
    end

    local function encode(v)
        if typeof(v) == "Color3" then
            return { __c = true, r = math.floor(v.R * 255 + 0.5), g = math.floor(v.G * 255 + 0.5), b = math.floor(v.B * 255 + 0.5) }
        end
        return v
    end
    local function decode(v)
        if type(v) == "table" and v.__c then return Color3.fromRGB(v.r or 0, v.g or 0, v.b or 0) end
        return v
    end

    function W:SaveConfig(silent)
        local path = configPath()
        if not path or not (writefile and makefolder) then return false end
        local data = {}
        for _, f in ipairs(self._regOrder) do
            local r = self._reg[f]
            local ok, v = pcall(r.get)
            if ok and v ~= nil then data[f] = encode(v) end
        end
        local ok = pcall(function()
            pcall(function() if not isfolder("AuralisUi") then makefolder("AuralisUi") end end)
            writefile(path, HttpService:JSONEncode({ Flags = data }))
        end)
        if ok and not silent then self:Notify({ Title = "Config", Content = "Saved", Type = "success" }) end
        return ok
    end
    function W:LoadConfig(silent)
        self._loaded = true
        local path = configPath()
        if not path or not (isfile and readfile) or not isfile(path) then return false end
        local ok, data = pcall(function() return HttpService:JSONDecode(readfile(path)) end)
        if not ok or type(data) ~= "table" or type(data.Flags) ~= "table" then return false end
        for _, f in ipairs(self._regOrder) do      -- registration order: theme first, then custom accent
            local v = data.Flags[f]
            local r = self._reg[f]
            if v ~= nil and r then pcall(r.set, decode(v), false) end
        end
        if not silent then self:Notify({ Title = "Config", Content = "Loaded", Type = "success" }) end
        return true
    end
    function W:ResetConfig()
        for _, f in ipairs(self._regOrder) do
            local r = self._reg[f]
            if r and r.default ~= nil then pcall(r.set, r.default, false) end
        end
    end

    -- global key handling (toggle key, keybinds, rebinding) -----------
    W._listening = nil
    connect(UserInputService.InputBegan, function(i, gp)
        if W._listening then
            local fn = W._listening
            W._listening = nil
            if i.UserInputType == Enum.UserInputType.Keyboard then
                if i.KeyCode == Enum.KeyCode.Escape or i.KeyCode == Enum.KeyCode.Backspace then fn(nil) else fn(i.KeyCode) end
            else
                fn(false)
            end
            return
        end
        if gp then return end
        if i.UserInputType ~= Enum.UserInputType.Keyboard then return end
        if i.KeyCode == toggleKey then W:Toggle() return end
        for _, b in ipairs(W._binds) do
            if b.key and b.key == i.KeyCode then
                if b.mode == "Hold" then fire(b.set, true)
                elseif b.mode == "Toggle" then fire(b.flip)
                end
            end
        end
    end)
    connect(UserInputService.InputEnded, function(i)
        if i.UserInputType ~= Enum.UserInputType.Keyboard then return end
        for _, b in ipairs(W._binds) do
            if b.key and b.key == i.KeyCode and b.mode == "Hold" then fire(b.set, false) end
        end
    end)

    -- open / close -----------------------------------------------------
    function W:SetVisible(v)
        self._isOpen = v and true or false
        holder.Visible = self._isOpen
        if not self._isOpen then self:_closePopup() end
    end
    function W:Toggle() self:SetVisible(not self._isOpen) end
    function W:IsOpen() return self._isOpen end

    -- "toggle ui" button -----------------------------------------------
    local launcher = new("TextButton", { Parent = gui, BackgroundColor3 = C.sec1, Text = "", AutoButtonColor = false, AnchorPoint = Vector2.new(0, 1),
        Position = UDim2.new(0, 14, 1, -14), Size = UDim2.fromOffset(isMobile and 90 or 75, isMobile and 52 or 50), ZIndex = 50, Visible = W._ui.launcher })
    corner(launcher, 10)
    stroke(launcher, C.border, 1)
    lbl(launcher, "toggle ui", 14, C.text, false, { Size = UDim2.new(1, 0, 1, 0), TextXAlignment = Enum.TextXAlignment.Center })
    do
        local sp, sm, moved
        dragHelper(launcher, function(i) sp = launcher.Position; sm = i.Position; moved = false end, function(i)
            if not sm then return end
            local d = i.Position - sm
            if math.abs(d.X) + math.abs(d.Y) > 6 then moved = true end
            if moved then launcher.Position = UDim2.new(sp.X.Scale, sp.X.Offset + d.X, sp.Y.Scale, sp.Y.Offset + d.Y) end
        end, function() if not moved then W:Toggle() end end)
    end
    function W:SetLauncher(v) W._ui.launcher = v and true or false; launcher.Visible = W._ui.launcher end

    -- watermark --------------------------------------------------------
    local wm = new("Frame", { Parent = gui, BackgroundColor3 = C.bg, AnchorPoint = Vector2.new(1, 0), Position = UDim2.new(1, -14, 0, 14),
        Size = UDim2.new(0, 0, 0, 26), AutomaticSize = Enum.AutomaticSize.X, ZIndex = 40, Visible = W._ui.watermark })
    corner(wm, 4)
    stroke(wm, C.border, 1)
    local wmLine = new("Frame", { Parent = wm, Size = UDim2.new(1, -8, 0, 2), Position = UDim2.new(0, 4, 0, 0), ZIndex = 41 })
    W:_bindAccent(wmLine, "BackgroundColor3")
    local wmText = lbl(wm, "", 14, C.text, true, { AutomaticSize = Enum.AutomaticSize.X, Size = UDim2.new(0, 0, 1, 0), ZIndex = 41, RichText = true })
    pad(wmText, 10, 1, 10, 0)
    function W:SetWatermark(v) W._ui.watermark = v and true or false; wm.Visible = W._ui.watermark end

    -- notifications (top-left stack, slide in, progress bar) ----------
    local notifHolder = new("Frame", { Parent = gui, BackgroundTransparency = 1, Position = isMobile and UDim2.new(0, 12, 0, 12) or UDim2.new(0, 20, 0, 50),
        Size = UDim2.new(0, 210, 1, -60), ZIndex = 150 })
    new("UIListLayout", { Parent = notifHolder, Padding = UDim.new(0, 10), SortOrder = Enum.SortOrder.LayoutOrder })

    local kindColor = { info = nil, success = C.good, warning = C.warn, error = C.bad }
    function W:Notify(o)
        if type(o) == "string" then o = { Content = o } end
        o = o or {}
        if not self._ui.notify then return end
        local title = opt(o, "Title", "title") or name
        local text = opt(o, "Content", "content", "Text", "text") or ""
        local dur = opt(o, "Duration", "duration") or 3
        local kind = string.lower(opt(o, "Type", "type") or "info")
        local col = kindColor[kind]
        local wrap = new("Frame", { Parent = notifHolder, BackgroundTransparency = 1, Size = UDim2.new(0, 210, 0, 0), AutomaticSize = Enum.AutomaticSize.Y })
        local card = new("CanvasGroup", { Parent = wrap, BackgroundColor3 = C.bg, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
            Position = UDim2.new(0, -230, 0, 0) })
        corner(card, 3)
        stroke(card, C.border, 1)
        local inner = new("Frame", { Parent = card, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y })
        vlist(inner, 2)
        pad(inner, 9, 6, 8, 17)
        lbl(inner, tostring(title), 14, C.text, true, { Size = UDim2.new(1, 0, 0, 16), LayoutOrder = 1 })
        lbl(inner, tostring(text), 14, C.hoverTx, false, { Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
            TextWrapped = true, LayoutOrder = 2, TextYAlignment = Enum.TextYAlignment.Top })
        local bar = new("Frame", { Parent = card, BackgroundColor3 = col or accent, AnchorPoint = Vector2.new(0, 1), Position = UDim2.new(0, 8, 1, -6),
            Size = UDim2.new(0, 0, 0, 5) })
        corner(bar, 999)
        if not col then W:_bindAccent(bar, "BackgroundColor3") end
        tw(card, { Position = UDim2.new(0, 0, 0, 0) }, 0.5, Enum.EasingStyle.Quad)
        tw(bar, { Size = UDim2.new(1, -16, 0, 5) }, dur, Enum.EasingStyle.Linear)
        task.delay(dur, function()
            tw(card, { GroupTransparency = 1, Position = UDim2.new(0, -230, 0, 0) }, 0.6, Enum.EasingStyle.Quad)
            task.delay(0.65, function() pcall(function() wrap:Destroy() end) end)
        end)
    end

    -- dialog -----------------------------------------------------------
    function W:Dialog(o)
        o = o or {}
        self:_closePopup()
        local dim = new("TextButton", { Parent = main, BackgroundColor3 = rgb(0, 0, 0), BackgroundTransparency = 0.45, Text = "",
            AutoButtonColor = false, Size = UDim2.new(1, 0, 1, 0), ZIndex = 120 })
        corner(dim, 10)
        local card = new("Frame", { Parent = dim, BackgroundColor3 = C.sec1, AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.new(0.5, 0, 0.5, 0),
            Size = UDim2.new(0, math.min(330, winW - 40), 0, 0), AutomaticSize = Enum.AutomaticSize.Y, ZIndex = 121 })
        corner(card, 7)
        pad(card, 1, 1, 1, 1)
        local inner = new("Frame", { Parent = card, BackgroundColor3 = C.sec2, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, ZIndex = 121 })
        corner(inner, 7)
        vlist(inner, 10)
        pad(inner, 14, 14, 14, 14)
        lbl(inner, tostring(opt(o, "Title", "title") or name), 16, C.text, true, { Size = UDim2.new(1, 0, 0, 20), LayoutOrder = 1, ZIndex = 122 })
        lbl(inner, tostring(opt(o, "Content", "content", "Text") or ""), 14, C.sub, false, { Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
            TextWrapped = true, LayoutOrder = 2, TextYAlignment = Enum.TextYAlignment.Top, ZIndex = 122 })
        local row = new("Frame", { Parent = inner, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 30), LayoutOrder = 3, ZIndex = 122 })
        new("UIListLayout", { Parent = row, FillDirection = Enum.FillDirection.Horizontal, HorizontalAlignment = Enum.HorizontalAlignment.Right,
            Padding = UDim.new(0, 8), SortOrder = Enum.SortOrder.LayoutOrder, VerticalAlignment = Enum.VerticalAlignment.Center })
        local cb = opt(o, "Callback", "callback")
        local function done(v) pcall(function() dim:Destroy() end); fire(cb, v) end
        if o.CancelText ~= false then
            local b = new("TextButton", { Parent = row, BackgroundColor3 = C.control, Text = o.CancelText or "Cancel", TextSize = 14, FontFace = fonts.reg,
                TextColor3 = C.text, AutoButtonColor = false, Size = UDim2.new(0, 84, 0, 28), LayoutOrder = 1, ZIndex = 123 })
            corner(b, 3)
            b.MouseButton1Click:Connect(function() done(false) end)
        end
        local ok = new("TextButton", { Parent = row, BackgroundColor3 = C.control, Text = o.ConfirmText or "OK", TextSize = 14, FontFace = fonts.reg,
            AutoButtonColor = false, Size = UDim2.new(0, 84, 0, 28), LayoutOrder = 2, ZIndex = 123 })
        W:_bindAccent(ok, "TextColor3")
        corner(ok, 3)
        ok.MouseButton1Click:Connect(function() done(true) end)
    end

    ------------------------------------------------------------------
    -- TABS
    ------------------------------------------------------------------
    local order = 0
    local activeTab

    function W:AddCategory(text)
        order = order + 1
        local l = lbl(tabHolder, string.upper(tostring(text)), 12, C.dim2, true, { LayoutOrder = order, Size = UDim2.new(1, 0, 0, 22) })
        pad(l, 6, 4, 0, 0)
        table.insert(self._tabs, { _applyCompact = function(c) l.Visible = not c end })
        return l
    end

    local function showSub(tab, sub, animate)
        for _, s in ipairs(tab._subs) do
            local on = (s == sub)
            s._page.scroll.Visible = on and (activeTab == tab)
            if s._btn then
                tw(s._btn.label, { TextColor3 = on and C.text or C.dim2 }, 0.25)
                tw(s._btn.line, { BackgroundTransparency = on and 0 or 1 }, 0.25)
            end
        end
        tab._activeSub = sub
        W:_closePopup()
        if animate then playFade() end
    end

    local function selectTab(tab, animate)
        if activeTab and activeTab ~= tab then
            activeTab._bar.Visible = false
            for _, s in ipairs(activeTab._subs) do s._page.scroll.Visible = false end
            tw(activeTab._btn, { BackgroundTransparency = 1 }, 0.25)
            tw(activeTab._name, { TextColor3 = C.dim }, 0.25)
            tab._restoreIcon(false)
            activeTab._restoreIcon(false)
        end
        activeTab = tab
        tab._bar.Visible = true
        tw(tab._btn, { BackgroundTransparency = 0 }, 0.25)
        tw(tab._name, { TextColor3 = C.text }, 0.25)
        tab._restoreIcon(true)
        showSub(tab, tab._activeSub or tab._subs[1], animate)
        W._activeTab = tab
    end

    function W:AddTab(tabName, icon)
        order = order + 1
        local tab = setmetatable({ _win = self, _subs = {} }, Tab)
        tab.Name = tabName

        local btn = new("TextButton", { Parent = tabHolder, BackgroundColor3 = C.tabOn, BackgroundTransparency = 1, Text = "", AutoButtonColor = false,
            LayoutOrder = order, Size = UDim2.new(1, 0, 0, isMobile and 40 or 35) })
        corner(btn, 7)
        icon = icon or "◆"
        local iconL, iconProp
        -- Accept explicit Roblox image assets, but render emoji/symbol icons as text.
        -- Text icons avoid external asset dependencies and work on desktop and mobile.
        local iconText = tostring(icon)
        local isImageIcon = type(icon) == "string"
            and (string.find(string.lower(icon), "rbxassetid://", 1, true) == 1
                or string.find(string.lower(icon), "https://", 1, true) == 1
                or string.find(string.lower(icon), "http://", 1, true) == 1
                or tonumber(icon) ~= nil)
        if isImageIcon then
            local id = tonumber(icon) and ("rbxassetid://" .. icon) or icon
            iconL = new("ImageLabel", { Parent = btn, BackgroundTransparency = 1, Image = id, Size = UDim2.fromOffset(24, 24),
                AnchorPoint = Vector2.new(0, 0.5), Position = UDim2.new(0, 9, 0.5, 0), ImageColor3 = C.dim,
                ScaleType = Enum.ScaleType.Fit })
            iconProp = "ImageColor3"
        else
            iconL = lbl(btn, iconText, 22, C.dim, true, { Size = UDim2.fromOffset(26, 28), AnchorPoint = Vector2.new(0, 0.5),
                Position = UDim2.new(0, 8, 0.5, 0), TextXAlignment = Enum.TextXAlignment.Center,
                TextYAlignment = Enum.TextYAlignment.Center, TextScaled = false })
            iconProp = "TextColor3"
        end
        local nameL = lbl(btn, tostring(tabName), 16, C.dim, true, { Size = UDim2.new(1, -48, 1, 0), Position = UDim2.new(0, 42, 0, -1),
            TextTruncate = Enum.TextTruncate.AtEnd })
        tab._btn, tab._name, tab._icon = btn, nameL, iconL

        -- icon is dim when inactive, accent when active
        local isActive = false
        tab._restoreIcon = function(on)
            isActive = on
            tw(iconL, { [iconProp] = on and W._accent or C.dim }, 0.25)
        end
        W:_onAccent(function(c) if isActive then iconL[iconProp] = c end end)

        tab._applyCompact = function(c)
            nameL.Visible = not c
            iconL.Position = c and UDim2.new(0.5, -13, 0.5, 0) or UDim2.new(0, 8, 0.5, 0)
        end
        tab._applyCompact(compact)

        connect(btn.MouseEnter, function() if activeTab ~= tab then tw(nameL, { TextColor3 = C.hoverTx }, 0.15) end end)
        connect(btn.MouseLeave, function() if activeTab ~= tab then tw(nameL, { TextColor3 = C.dim }, 0.15) end end)
        btn.MouseButton1Click:Connect(function() if activeTab ~= tab then selectTab(tab, true) end end)

        -- top bar strip for this tab
        local bar = new("ScrollingFrame", { Parent = topBar, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 1, 0), Visible = false,
            CanvasSize = UDim2.new(0, 0, 0, 0), AutomaticCanvasSize = Enum.AutomaticSize.X, ScrollBarThickness = 0,
            ScrollingDirection = Enum.ScrollingDirection.X })
        new("UIListLayout", { Parent = bar, FillDirection = Enum.FillDirection.Horizontal, Padding = UDim.new(0, 7), SortOrder = Enum.SortOrder.LayoutOrder,
            VerticalAlignment = Enum.VerticalAlignment.Center })
        pad(bar, 14, 0, 14, 1)
        tab._bar = bar
        tab._title = lbl(bar, tostring(tabName), 18, C.text, true, { Size = UDim2.new(0, 0, 0, 30), AutomaticSize = Enum.AutomaticSize.X, LayoutOrder = 0 })

        local page = self:_newPage()
        local sub = { _page = page, _tab = tab, Name = tabName }
        tab._subs[1] = sub

        table.insert(self._tabs, tab)
        if not activeTab then selectTab(tab, false) end
        return tab
    end

    function Tab:AddSubTabs(names)
        local win = self._win
        self._title.Visible = false
        local result = {}
        for idx, n in ipairs(names) do
            local sub
            if idx == 1 then
                sub = self._subs[1]
                sub.Name = n
            else
                sub = { _page = win:_newPage(), _tab = self, Name = n }
                self._subs[idx] = sub
            end
            local b = new("TextButton", { Parent = self._bar, BackgroundTransparency = 1, Text = "", AutoButtonColor = false,
                LayoutOrder = idx, Size = UDim2.new(0, 0, 0, 39), AutomaticSize = Enum.AutomaticSize.X })
            corner(b, 7)
            local l = lbl(b, tostring(n), 16, idx == 1 and C.text or C.dim2, true, { Size = UDim2.new(0, 0, 1, 0), AutomaticSize = Enum.AutomaticSize.X })
            pad(l, 10, 0, 10, 0)
            local line = new("Frame", { Parent = b, AnchorPoint = Vector2.new(0, 1), Position = UDim2.new(0, 10, 1, 1), Size = UDim2.new(1, -20, 0, 3),
                BackgroundTransparency = (idx == 1) and 0 or 1 })
            win:_bindAccent(line, "BackgroundColor3")
            corner(line, 999)
            sub._btn = { label = l, line = line }
            connect(b.MouseEnter, function() if self._activeSub ~= sub then tw(l, { TextColor3 = C.hoverTx }, 0.15) end end)
            connect(b.MouseLeave, function() if self._activeSub ~= sub then tw(l, { TextColor3 = C.dim2 }, 0.15) end end)
            b.MouseButton1Click:Connect(function() if self._activeSub ~= sub then showSub(self, sub, true) end end)
            setmetatable(sub, Tab)
            sub._win = win
            sub._isSub = true
            result[idx] = sub
            result[n] = sub
        end
        if activeTab == self then showSub(self, self._subs[1], false) end
        return result
    end

    local function pageOf(t)
        if t._isSub then return t._page end
        return t._subs[1]._page
    end
    function Tab:AddSection(a, b)
        local o = type(a) == "table" and a or { Name = a, Collapsed = b }
        local page = pageOf(self)
        local side = opt(o, "Side", "side")
        if side then side = (string.lower(tostring(side)) == "right") and "Right" or "Left"
        else side = (page.nr < page.nl) and "Right" or "Left" end
        if side == "Right" then page.nr = page.nr + 1 else page.nl = page.nl + 1 end
        return Section._new(self._win, page, o, side)
    end
    for _, m in ipairs(ELEMENTS) do
        Tab[m] = function(self, ...)
            self._default = self._default or self:AddSection({ Name = nil })
            return self._default[m](self._default, ...)
        end
    end

    ------------------------------------------------------------------
    -- DESTROY
    ------------------------------------------------------------------
    function W:Destroy()
        self:SaveConfig(true)
        for _, c in ipairs(self._conns) do pcall(function() c:Disconnect() end) end
        pcall(function() gui:Destroy() end)
        if env.__AuralisWindow == self then env.__AuralisWindow = nil end
    end
    env.__AuralisWindow = W

    -- no-ops kept from earlier versions so old scripts do not error
    function W:SetFont() end
    function W:SetCorners() end
    function W:SetAnim() end
    function W:SetGlass() end
    function W:SetAmbient() end
    function W:SetGlow() end
    function W:ApplyPreset() end
    function W:AddQuickAction(n, icon, cb)
        if W._quick then W._quick(n, cb) end
    end

    function W:_setScale(v)
        self._ui.scale = v
        applySize(winW, winH)
        applyCompact()
    end

    applySize(winW, winH)
    applyCompact()

    -- watermark + live stats share one heartbeat
    local fpsNow, pingNow = 60, 0
    do
        local acc, frames = 0, 0
        connect(RunService.Heartbeat, function(dt)
            acc = acc + dt
            frames = frames + 1
            if acc >= 0.5 then
                fpsNow = math.floor(frames / acc + 0.5)
                local ok, p = pcall(function() return Stats.Network.ServerStatsItem["Data Ping"]:GetValue() end)
                if ok and type(p) == "number" then pingNow = math.floor(p + 0.5) end
                acc, frames = 0, 0
                if W._ui.watermark then
                    wmText.Text = name .. suffix .. '  <font color="rgb(72,72,73)">|</font>  ' .. fpsNow .. " fps  " ..
                        '<font color="rgb(72,72,73)">|</font>  ' .. pingNow .. " ms"
                end
                if W._onStats then W._onStats() end
            end
        end)
    end

    ------------------------------------------------------------------
    -- HOME
    ------------------------------------------------------------------
    if opts.Home ~= false then
        local home = W:AddTab("Home", "🏠")
        local hero = home:AddSection({ Name = "Welcome", Side = "Left" })
        local who = LocalPlayer and (LocalPlayer.DisplayName or LocalPlayer.Name) or "player"
        hero:AddParagraph({ Title = "Hello, " .. tostring(who), Text = (subtitle ~= "" and (subtitle .. "  -  ") or "") .. name .. suffix .. " v" .. tostring(version) })
        local st = home:AddSection({ Name = "Live", Side = "Left" })
        local fpsS = st:AddStat({ Name = "FPS", Value = "-" })
        local pingS = st:AddStat({ Name = "Ping", Value = "-" })
        local plS = st:AddStat({ Name = "Players", Value = "-" })
        local sessS = st:AddStat({ Name = "Session", Value = "0m 00s" })
        W._onStats = function()
            if not W._isOpen then return end
            fpsS:Set(tostring(fpsNow))
            pingS:Set(pingNow .. " ms")
            local ok2, n = pcall(function() return #Players:GetPlayers() end)
            if ok2 then plS:Set(tostring(n)) end
            sessS:Set(fmtTime(os.clock() - W._t0))
        end

        local qa = home:AddSection({ Name = "Quick actions", Side = "Right" })
        qa:AddButton({ Name = "Rejoin server", Callback = function()
            pcall(function() TeleportService:TeleportToPlaceInstance(game.PlaceId, game.JobId, LocalPlayer) end)
        end })
        qa:AddButton({ Name = "Copy JobId", Callback = function() setClip(tostring(game.JobId)); W:Notify({ Title = "Copied", Content = "JobId copied", Type = "success" }) end })
        qa:AddButton({ Name = "Copy PlaceId", Callback = function() setClip(tostring(game.PlaceId)); W:Notify({ Title = "Copied", Content = "PlaceId copied", Type = "success" }) end })
        W._quick = function(n, cb) qa:AddButton({ Name = n, Callback = cb }) end
        for _, q in ipairs(opts.QuickActions or {}) do
            qa:AddButton({ Name = q.Name or "Action", Callback = q.Callback })
        end

        if opts.Changelog and #opts.Changelog > 0 then
            local cl = home:AddSection({ Name = "What's new", Side = "Right" })
            for _, e in ipairs(opts.Changelog) do
                local lines = {}
                for _, n in ipairs(e.Notes or {}) do table.insert(lines, "- " .. tostring(n)) end
                cl:AddParagraph({ Title = "v" .. tostring(e.Version or "?"), Text = table.concat(lines, "\n") })
            end
        end
        if opts.Links and #opts.Links > 0 then
            local lk = home:AddSection({ Name = "Community", Side = "Left" })
            for _, l in ipairs(opts.Links) do
                lk:AddButton({ Name = l.Name or "Link", Description = l.Url, Callback = function()
                    setClip(tostring(l.Url))
                    W:Notify({ Title = l.Name or "Link", Content = "Link copied to clipboard", Type = "success" })
                end })
            end
        end
        local act = home:AddSection({ Name = "Activity", Side = "Right" })
        local console = act:AddConsole({ Height = 120 })
        function W:Log(text, kind) console:Log(text, kind) end
        W:Log("Interface loaded", "success")
    else
        function W:Log() end
    end

    ------------------------------------------------------------------
    -- SETTINGS  (built last so it sits at the bottom of the sidebar)
    ------------------------------------------------------------------
    function W:_buildSettings()
        if self._settingsBuilt or opts.Settings == false then return end
        self._settingsBuilt = true
        local st = self:AddTab("Settings", "⚙️")
        local th = st:AddSection({ Name = "Theme", Side = "Left" })
        self._themeDD = th:AddDropdown({ Name = "Theme", Options = THEME_ORDER, Default = self._theme, Flag = "__Theme", Callback = function(n) self:SetTheme(n) end })
        th:AddThemeGallery()
        self._accentPicker = th:AddColorPicker({ Name = "Custom accent", Default = self._accent, Flag = "__Accent", Callback = function(c) self:SetAccent(c) end })

        local ui = st:AddSection({ Name = "Interface", Side = "Right" })
        ui:AddKeybind({ Name = "Menu key", Default = toggleKey, Flag = "__MenuKey", Callback = function(k) if k then toggleKey = k end end })
        ui:AddSlider({ Name = "UI scale", Min = 0.5, Max = 1.2, Step = 0.05, Default = self._ui.scale, Flag = "__Scale", Callback = function(v) self:_setScale(v) end })
        ui:AddToggle({ Name = "Notifications", Default = true, Flag = "__Notify", Callback = function(v) self._ui.notify = v end })
        ui:AddToggle({ Name = "Toggle-ui button", Description = "Small button that opens the menu", Default = self._ui.launcher, Flag = "__Launcher", Callback = function(v) self:SetLauncher(v) end })
        ui:AddToggle({ Name = "Watermark", Description = "FPS and ping bar", Default = self._ui.watermark, Flag = "__Watermark", Callback = function(v) self:SetWatermark(v) end })

        local cf = st:AddSection({ Name = "Config", Side = "Left" })
        cf:AddButton({ Name = "Save config", Callback = function() if not configName then self:Notify({ Title = "Config", Content = "No ConfigName set", Type = "warning" }) else self:SaveConfig() end end })
        cf:AddButton({ Name = "Load config", Callback = function() self:LoadConfig() end })
        cf:AddButton({ Name = "Reset to defaults", Style = "Danger", Callback = function()
            self:Dialog({ Title = "Reset", Content = "Reset every option to its default?", ConfirmText = "Reset", Callback = function(ok) if ok then self:ResetConfig() end end })
        end })

        local ss = st:AddSection({ Name = "Session", Side = "Right" })
        ss:AddStat({ Name = "Game", Value = tostring(game.PlaceId), Copy = true })
        ss:AddStat({ Name = "Version", Value = tostring(version) })
        ss:AddButton({ Name = "Unload " .. name, Style = "Danger", Callback = function() self:Destroy() end })
    end

    return W
end

----------------------------------------------------------------------
-- SECTION
----------------------------------------------------------------------
function Section._new(win, page, o, side)
    local self = setmetatable({ _win = win, _page = page, _side = side, _n = 0, _count = 0 }, Section)
    local title = opt(o, "Name", "Title", "name", "title")
    local collapsed = opt(o, "Collapsed", "collapsed") and true or false
    local collapsible = opt(o, "Collapsible", "collapsible") or collapsed
    local hasToggle = opt(o, "Toggle", "toggle") and true or false
    page.sections[#page.sections + 1] = self

    local outline = new("Frame", { Parent = (win._isStacked() and page.left) or (side == "Right" and page.right or page.left),
        BackgroundColor3 = C.sec1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, LayoutOrder = #page.sections })
    corner(outline, 7)
    pad(outline, 1, 1, 1, 1)
    local inline = new("Frame", { Parent = outline, BackgroundColor3 = C.sec2, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y })
    corner(inline, 7)
    vlist(inline, 0)
    self._outline = outline

    if title then
        local header = new("TextButton", { Parent = inline, BackgroundColor3 = C.head, AutoButtonColor = false, Text = "", LayoutOrder = 1,
            Size = UDim2.new(1, 0, 0, isMobile and 38 or 35) })
        corner(header, 7)
        new("Frame", { Parent = header, BackgroundColor3 = C.head, AnchorPoint = Vector2.new(0, 1), Position = UDim2.new(0, 0, 1, 0), Size = UDim2.new(1, 0, 0, 8) })
        local iconId = opt(o, "Icon", "icon")
        if iconId then
            if tonumber(iconId) then iconId = "rbxassetid://" .. iconId end
            local ic = new("ImageLabel", { Parent = header, BackgroundTransparency = 1, Image = iconId, AnchorPoint = Vector2.new(0, 0.5),
                Position = UDim2.new(0, 10, 0.5, 0), Size = UDim2.fromOffset(22, 22) })
            win:_bindAccent(ic, "ImageColor3")
        else
            local dia = new("Frame", { Parent = header, AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.new(0, 21, 0.5, 0),
                Size = UDim2.fromOffset(9, 9), Rotation = 45 })
            win:_bindAccent(dia, "BackgroundColor3")
            corner(dia, 2)
        end
        lbl(header, tostring(title), 16, C.text, true, { Position = UDim2.new(0, 40, 0, -1), Size = UDim2.new(1, -96, 1, 0), TextTruncate = Enum.TextTruncate.AtEnd })
        new("Frame", { Parent = header, BackgroundColor3 = C.line, AnchorPoint = Vector2.new(0, 1), Position = UDim2.new(0, 0, 1, 0), Size = UDim2.new(1, 0, 0, 1) })
        self._header = header
        if collapsible then
            local chev = lbl(header, collapsed and "+" or "-", 18, C.dim, true, { AnchorPoint = Vector2.new(1, 0.5), Position = UDim2.new(1, -12, 0.5, 0),
                Size = UDim2.fromOffset(16, 16), TextXAlignment = Enum.TextXAlignment.Center })
            header.MouseButton1Click:Connect(function()
                collapsed = not collapsed
                self._body.Visible = not collapsed
                chev.Text = collapsed and "+" or "-"
            end)
        end
    end

    local body = new("Frame", { Parent = inline, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
        LayoutOrder = 2, Visible = not collapsed })
    vlist(body, 7)
    pad(body, 10, 10, 10, 15)
    self._body = body

    -- header pill: fades the card when switched off
    if hasToggle and title then
        local dimmer = new("Frame", { Parent = outline, BackgroundColor3 = rgb(0, 0, 0), BackgroundTransparency = 1, Size = UDim2.new(1, 0, 1, 0), ZIndex = 5 }, true)
        corner(dimmer, 7)
        local state = opt(o, "Default", "default")
        if state == nil then state = true end
        local flag = opt(o, "Flag", "flag") or win:_flagId()
        local cb = opt(o, "Callback", "callback")
        local pill = new("TextButton", { Parent = self._header, AutoButtonColor = false, Text = "", AnchorPoint = Vector2.new(1, 0.5),
            Position = UDim2.new(1, -9, 0.5, 0), Size = UDim2.fromOffset(36, 18), BackgroundColor3 = C.off, ZIndex = 6 })
        corner(pill, 999)
        local pin = new("Frame", { Parent = pill, BackgroundColor3 = C.offIn, Position = UDim2.fromOffset(1, 1), Size = UDim2.new(1, -2, 1, -2), ZIndex = 6 })
        corner(pin, 999)
        local knob = new("Frame", { Parent = pill, BackgroundColor3 = C.offKnob, AnchorPoint = Vector2.new(0, 0.5), Position = UDim2.new(0, 2, 0.5, 0),
            Size = UDim2.fromOffset(12, 12), ZIndex = 7 })
        corner(knob, 999)
        local function render(anim)
            local t = anim and 0.25 or 0
            local a = win._accent
            local function go(inst, props) if t > 0 then tw(inst, props, t, Enum.EasingStyle.Quad) else for k, v in pairs(props) do inst[k] = v end end end
            go(pill, { BackgroundColor3 = state and a or C.off })
            go(pin, { BackgroundColor3 = state and a or C.offIn })
            go(knob, { Position = UDim2.new(0, state and 22 or 2, 0.5, 0), BackgroundColor3 = state and rgb(255, 255, 255) or C.offKnob })
            go(dimmer, { BackgroundTransparency = state and 1 or 0.8 })
        end
        win:_onAccent(function() render(false) end)
        render(false)
        local el = {}
        function el:Get() return state end
        function el:Set(v, silent)
            v = v and true or false
            if v == state then return end
            state = v
            render(true)
            win:_changed(flag, v)
            if not silent then fire(cb, v) end
        end
        win:_register(flag, function() return state end, function(v, s) el:Set(v, s) end, state)
        pill.MouseButton1Click:Connect(function() el:Set(not state) end)
        self.Toggle = el
    end
    return self
end

-- layout order slot: elements after the first get a 1px separator in front of them
function Section:_slot(o)
    self._n = self._n + 1
    if self._count > 0 and not (o and type(o) == "table" and o.Separator == false) then
        new("Frame", { Parent = self._body, BackgroundColor3 = C.line, Size = UDim2.new(1, 0, 0, 1), LayoutOrder = self._n * 2 - 1 })
    end
    self._count = self._count + 1
    return self._n * 2
end

-- creates a row: top (name + control area), optional description
function Section:_row(o, reserve, nameText)
    local win = self._win
    local row = new("Frame", { Parent = self._body, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0),
        AutomaticSize = Enum.AutomaticSize.Y, LayoutOrder = self:_slot(o) })
    vlist(row, 4)
    local top = new("Frame", { Parent = row, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, RH), LayoutOrder = 1 })
    local nameL
    local text = nameText
    if text == nil then text = opt(o, "Name", "name") end
    if text ~= nil then
        nameL = lbl(top, tostring(text), 16, C.text, false, { Size = UDim2.new(1, -(reserve or 0), 1, 0), TextTruncate = Enum.TextTruncate.AtEnd })
        pad(nameL, 5, 0, 0, 0)
        local badge = opt(o, "Badge", "badge")
        if badge then
            local b = lbl(top, string.upper(tostring(badge)), 11, C.text, true, { AnchorPoint = Vector2.new(0, 0.5),
                Position = UDim2.new(0, nameL.TextBounds.X + 16, 0.5, 0), AutomaticSize = Enum.AutomaticSize.XY, Size = UDim2.new(0, 0, 0, 15),
                BackgroundTransparency = 0.8, TextXAlignment = Enum.TextXAlignment.Center })
            win:_bindAccent(b, "BackgroundColor3")
            win:_bindAccent(b, "TextColor3")
            corner(b, 3)
            pad(b, 5, 0, 5, 0)
        end
    end
    local desc = opt(o, "Description", "description", "Info")
    if desc then
        local d = lbl(row, tostring(desc), 15, C.sub, false, { Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, TextWrapped = true,
            TextYAlignment = Enum.TextYAlignment.Top, LayoutOrder = 9 })
        pad(d, 5, 0, 5, 0)
    end
    local tipText = opt(o, "Tooltip", "tooltip")
    if tipText then win:_tooltip(row, tostring(tipText)) end
    return row, top, nameL
end

local function setupEl(self, o, getter, setter, default)
    local win = self._win
    local flag = opt(o, "Flag", "flag") or win:_flagId()
    win:_register(flag, getter, setter, default)
    return flag
end

-- LABEL / PARAGRAPH / DIVIDER -----------------------------------------
function Section:AddLabel(text)
    local l = lbl(self._body, tostring(text or ""), 15, C.sub, false, { Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
        TextWrapped = true, TextYAlignment = Enum.TextYAlignment.Top, LayoutOrder = self:_slot() })
    pad(l, 5, 0, 5, 0)
    local el = {}
    function el:Set(t) l.Text = tostring(t) end
    function el:Get() return l.Text end
    return el
end

function Section:AddParagraph(o)
    if type(o) == "string" then o = { Text = o } end
    local f = new("Frame", { Parent = self._body, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, LayoutOrder = self:_slot(o) })
    vlist(f, 3)
    pad(f, 5, 0, 5, 0)
    local t = opt(o, "Title", "Name")
    local tl
    if t then tl = lbl(f, tostring(t), 16, C.text, true, { Size = UDim2.new(1, 0, 0, 20), LayoutOrder = 1 }) end
    local bl = lbl(f, tostring(opt(o, "Text", "Content", "Description") or ""), 15, C.sub, false, { Size = UDim2.new(1, 0, 0, 0),
        AutomaticSize = Enum.AutomaticSize.Y, TextWrapped = true, TextYAlignment = Enum.TextYAlignment.Top, LayoutOrder = 2 })
    local el = {}
    function el:Set(text) bl.Text = tostring(text) end
    function el:SetTitle(text) if tl then tl.Text = tostring(text) end end
    return el
end

function Section:AddDivider()
    new("Frame", { Parent = self._body, BackgroundColor3 = C.line, Size = UDim2.new(1, 0, 0, 1), LayoutOrder = self:_slot({ Separator = false }) })
end

-- BUTTON ----------------------------------------------------------------
function Section:AddButton(o)
    if type(o) == "string" then o = { Name = o } end
    local win = self._win
    local connect = win._connect
    local cb = opt(o, "Callback", "callback")
    local style = string.lower(opt(o, "Style", "style") or "default")
    local row = new("Frame", { Parent = self._body, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, LayoutOrder = self:_slot(o) })
    vlist(row, 4)
    local btn = new("TextButton", { Parent = row, BackgroundColor3 = C.control, AutoButtonColor = false, Text = tostring(opt(o, "Name", "name") or "Button"),
        TextSize = 14, FontFace = fonts.reg, TextColor3 = C.text, Size = UDim2.new(1, -8, 0, 30), LayoutOrder = 1 })
    btn.Position = UDim2.new(0, 4, 0, 0)
    corner(btn, 3)
    local function base()
        if style == "accent" then return win._accent end
        if style == "danger" then return rgb(60, 28, 30) end
        return C.control
    end
    if style == "accent" then btn.TextColor3 = rgb(15, 15, 18) end
    if style == "danger" then btn.TextColor3 = rgb(255, 120, 120) end
    btn.BackgroundColor3 = base()
    win:_onAccent(function() btn.BackgroundColor3 = base() end)
    local restTxt = btn.TextColor3
    connect(btn.MouseEnter, function() if style == "default" then tw(btn, { BackgroundColor3 = rgb(40, 40, 43) }, 0.15) end end)
    connect(btn.MouseLeave, function() tw(btn, { BackgroundColor3 = base() }, 0.15) end)
    btn.MouseButton1Click:Connect(function()
        if style == "default" then
            btn.TextColor3 = win._accent
            tw(btn, { TextColor3 = restTxt }, 0.35)
        else
            tw(btn, { BackgroundColor3 = base():Lerp(rgb(255, 255, 255), 0.18) }, 0.05)
            task.delay(0.08, function() tw(btn, { BackgroundColor3 = base() }, 0.3) end)
        end
        fire(cb)
    end)
    local desc = opt(o, "Description", "description")
    if desc then
        local d = lbl(row, tostring(desc), 15, C.sub, false, { Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, TextWrapped = true,
            LayoutOrder = 2, TextYAlignment = Enum.TextYAlignment.Top })
        pad(d, 5, 0, 5, 0)
    end
    local tipText = opt(o, "Tooltip", "tooltip")
    if tipText then win:_tooltip(btn, tostring(tipText)) end
    local el = {}
    function el:SetText(t) btn.Text = tostring(t) end
    function el:Fire() fire(cb) end
    return el
end

-- KEY BOX (toggle keybind + Keybind element) ----------------------------
local function keyBox(win, parent, init, onSet, mode, onMode)
    local key = init
    local box = new("TextButton", { Parent = parent, BackgroundColor3 = C.control, AutoButtonColor = false, Text = "", AnchorPoint = Vector2.new(1, 0.5),
        Size = UDim2.new(0, 0, 0, IH - 2), AutomaticSize = Enum.AutomaticSize.X, ZIndex = 3 })
    corner(box, 4)
    local txt = lbl(box, keyText(key), 14, C.keyTxt, false, { Size = UDim2.new(0, 0, 1, 0), AutomaticSize = Enum.AutomaticSize.X, ZIndex = 4,
        TextXAlignment = Enum.TextXAlignment.Center })
    pad(txt, 6, 1, 6, 0)
    box.MouseButton1Click:Connect(function()
        txt.Text = "..."
        win._listening = function(k)
            if k == false then txt.Text = keyText(key) return end
            key = k
            txt.Text = keyText(key)
            onSet(key)
        end
    end)
    -- right click: Hold / Toggle / Always
    if mode and onMode then
        box.MouseButton2Click:Connect(function()
            local modes = { "Hold", "Toggle", "Always" }
            win:_openPopup(box, 70, #modes * 22 + 8, function(inner)
                local l = new("UIListLayout", { Parent = inner, Padding = UDim.new(0, 2), SortOrder = Enum.SortOrder.LayoutOrder })
                pad(inner, 3, 3, 3, 3)
                for i, m in ipairs(modes) do
                    local b = new("TextButton", { Parent = inner, BackgroundTransparency = 1, Text = m, TextSize = 14, FontFace = fonts.reg,
                        TextColor3 = (m == mode) and win._accent or C.dim, TextXAlignment = Enum.TextXAlignment.Left,
                        Size = UDim2.new(1, 0, 0, 20), LayoutOrder = i, ZIndex = 101 })
                    pad(b, 5, 1, 5, 0)
                    b.MouseEnter:Connect(function() if m ~= mode then b.TextColor3 = C.hoverTx end end)
                    b.MouseLeave:Connect(function() b.TextColor3 = (m == mode) and win._accent or C.dim end)
                    b.MouseButton1Click:Connect(function()
                        mode = m
                        onMode(m)
                        win:_closePopup()
                    end)
                end
            end, nil, false)
        end)
    end
    local api = {}
    function api.set(k) key = k; txt.Text = keyText(k) end
    function api.setMode(m) mode = m end
    api.box = box
    return api
end

-- TOGGLE ----------------------------------------------------------------
function Section:AddToggle(o)
    local win = self._win
    local connect = win._connect
    local cb = opt(o, "Callback", "callback")
    local state = opt(o, "Default", "default") and true or false
    local default = state
    local style = string.lower(opt(o, "Style", "style") or "switch")
    local keyInit = keyFromName(opt(o, "Keybind", "keybind"))
    local hasKey = opt(o, "Keybind", "keybind") ~= nil
    local ctlW = (style == "checkbox") and 16 or 36
    local reserve = ctlW + 14 + (hasKey and 62 or 0)
    local row, top = self:_row(o, reserve)
    local hit = new("TextButton", { Parent = top, BackgroundTransparency = 1, Text = "", Size = UDim2.new(1, 0, 1, 0), ZIndex = 1 })

    local track, inner, knob, tick
    if style == "checkbox" then
        track = new("Frame", { Parent = top, AnchorPoint = Vector2.new(1, 0.5), Position = UDim2.new(1, -4, 0.5, 0), Size = UDim2.fromOffset(16, 16), BackgroundColor3 = C.boxOff, ZIndex = 2 })
        corner(track, 4)
        inner = new("Frame", { Parent = track, Position = UDim2.fromOffset(1, 1), Size = UDim2.new(1, -2, 1, -2), BackgroundColor3 = C.sec2, ZIndex = 2 })
        corner(inner, 4)
        tick = new("ImageLabel", { Parent = inner, BackgroundTransparency = 1, Image = ASSET.tick, ImageTransparency = 1, Rotation = 45,
            Position = UDim2.fromOffset(-1, 0), Size = UDim2.new(1, 2, 1, 2), ZIndex = 3 })
    else
        track = new("Frame", { Parent = top, AnchorPoint = Vector2.new(1, 0.5), Position = UDim2.new(1, -4, 0.5, 0), Size = UDim2.fromOffset(36, 18), BackgroundColor3 = C.off, ZIndex = 2 })
        corner(track, 999)
        inner = new("Frame", { Parent = track, Position = UDim2.fromOffset(1, 1), Size = UDim2.new(1, -2, 1, -2), BackgroundColor3 = C.offIn, ZIndex = 2 })
        corner(inner, 999)
        knob = new("Frame", { Parent = track, AnchorPoint = Vector2.new(0, 0.5), Position = UDim2.new(0, 2, 0.5, 0), Size = UDim2.fromOffset(12, 12), BackgroundColor3 = C.offKnob, ZIndex = 3 })
        corner(knob, 999)
    end

    local function render(animate)
        local t = animate and 0.25 or 0
        local a = win._accent
        local function go(inst, props, style_) if t > 0 then tw(inst, props, t, Enum.EasingStyle.Quad) else for k, v in pairs(props) do inst[k] = v end end end
        if style == "checkbox" then
            go(track, { BackgroundColor3 = state and a or C.boxOff })
            go(inner, { BackgroundColor3 = state and a or C.sec2 })
            go(tick, { ImageTransparency = state and 0 or 1, Rotation = state and 0 or 45 })
        else
            go(track, { BackgroundColor3 = state and a or C.off })
            go(inner, { BackgroundColor3 = state and a or C.offIn })
            go(knob, { Position = UDim2.new(0, state and 22 or 2, 0.5, 0), BackgroundColor3 = state and rgb(255, 255, 255) or C.offKnob })
        end
    end
    win:_onAccent(function() render(false) end)
    render(false)

    local el = {}
    local flag
    function el:Get() return state end
    function el:Set(v, silent)
        v = v and true or false
        if v == state then return end
        state = v
        render(true)
        win:_changed(flag, v)
        if not silent then fire(cb, v) end
    end
    flag = setupEl(self, o, function() return state end, function(v, s) el:Set(v, s) end, default)
    connect(hit.MouseButton1Click, function() el:Set(not state) end)

    if hasKey then
        local mode = opt(o, "KeyMode", "keymode") or "Toggle"
        local bind = { key = keyInit, mode = mode }
        bind.flip = function() el:Set(not state) end
        bind.set = function(v) el:Set(v) end
        table.insert(win._binds, bind)
        local kflag = flag .. "_Key"
        local mflag = flag .. "_Mode"
        local kb
        kb = keyBox(win, top, keyInit, function(k) bind.key = k; win:_changed(kflag, k and k.Name or nil) end, mode, function(m)
            bind.mode = m
            win:_changed(mflag, m)
            if m == "Always" then el:Set(true) end
        end)
        kb.box.Position = UDim2.new(1, -(ctlW + 12), 0.5, 0)
        win:_register(kflag, function() return bind.key and bind.key.Name or nil end, function(v) bind.key = keyFromName(v); kb.set(bind.key) end, keyInit and keyInit.Name or nil)
        win:_register(mflag, function() return bind.mode end, function(v) if v then bind.mode = v; kb.setMode(v) end end, mode)
        if mode == "Always" then el:Set(true, true) end
    end
    return el
end

-- SLIDER ----------------------------------------------------------------
function Section:AddSlider(o)
    local win = self._win
    local cb = opt(o, "Callback", "callback")
    local min = opt(o, "Min", "min") or 0
    local max = opt(o, "Max", "max") or 100
    local step = opt(o, "Step", "step", "Increment") or 1
    local suffix = opt(o, "Suffix", "suffix") or ""
    local value = math.clamp(opt(o, "Default", "default") or min, min, max)
    local default = value
    local row, top = self:_row(o, 84)
    local valL = lbl(top, "", 14, C.dim, true, { AnchorPoint = Vector2.new(1, 0), Position = UDim2.new(1, -4, 0, 0), Size = UDim2.new(0, 80, 1, 0), TextXAlignment = Enum.TextXAlignment.Right })
    local area = new("TextButton", { Parent = row, BackgroundTransparency = 1, Text = "", Size = UDim2.new(1, 0, 0, isMobile and 20 or 14), LayoutOrder = 2 })
    local bar = new("Frame", { Parent = area, BackgroundColor3 = C.control, AnchorPoint = Vector2.new(0, 0.5), Position = UDim2.new(0, 4, 0.5, 0), Size = UDim2.new(1, -8, 0, 4) })
    corner(bar, 999)
    local fill = new("Frame", { Parent = bar, Size = UDim2.new(0, 0, 1, 0) })
    win:_bindAccent(fill, "BackgroundColor3")
    corner(fill, 999)
    local knob = new("Frame", { Parent = fill, BackgroundColor3 = C.knob, AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.new(1, 0, 0.5, 0), Size = UDim2.fromOffset(12, 12) })
    corner(knob, 999)

    local function render(animate)
        local a = (max == min) and 0 or (value - min) / (max - min)
        if animate then tw(fill, { Size = UDim2.new(a, 0, 1, 0) }, 0.06, Enum.EasingStyle.Linear) else fill.Size = UDim2.new(a, 0, 1, 0) end
        valL.Text = fmtNum(value) .. suffix
    end
    render(false)

    local el, flag = {}, nil
    function el:Get() return value end
    function el:Set(v, silent)
        v = math.clamp(round(tonumber(v) or min, step, min), min, max)
        if v == value then return end
        value = v
        render(true)
        win:_changed(flag, v)
        if not silent then fire(cb, v) end
    end
    flag = setupEl(self, o, function() return value end, function(v, s) el:Set(v, s) end, default)

    local page = self._page
    win._drag(area, function()
        page.scroll.ScrollingEnabled = false
        tw(valL, { TextColor3 = C.text }, 0.2)
    end, function(i)
        local x0, w = bar.AbsolutePosition.X, bar.AbsoluteSize.X
        if w <= 0 then return end
        local a = math.clamp((i.Position.X - x0) / w, 0, 1)
        el:Set(min + (max - min) * a)
    end, function()
        page.scroll.ScrollingEnabled = true
        tw(valL, { TextColor3 = C.dim }, 0.2)
    end)
    return el
end

-- STEPPER ---------------------------------------------------------------
function Section:AddStepper(o)
    local win = self._win
    local cb = opt(o, "Callback", "callback")
    local min = opt(o, "Min", "min") or 0
    local max = opt(o, "Max", "max") or 100
    local step = opt(o, "Step", "step") or 1
    local value = math.clamp(opt(o, "Default", "default") or min, min, max)
    local default = value
    local row, top = self:_row(o, 112)
    local ctl = new("Frame", { Parent = top, BackgroundTransparency = 1, AnchorPoint = Vector2.new(1, 0.5), Position = UDim2.new(1, -4, 0.5, 0), Size = UDim2.fromOffset(104, IH) })
    hlist(ctl, 4)
    local function mk(txt, order)
        local b = new("TextButton", { Parent = ctl, BackgroundColor3 = C.control, AutoButtonColor = false, Text = txt, TextSize = 16, FontFace = fonts.semi,
            TextColor3 = C.text, Size = UDim2.fromOffset(IH, IH), LayoutOrder = order })
        corner(b, 4)
        return b
    end
    local minus = mk("-", 1)
    local valL = lbl(ctl, "", 14, C.text, true, { Size = UDim2.new(1, -2 * (IH + 4), 1, 0), LayoutOrder = 2, TextXAlignment = Enum.TextXAlignment.Center })
    local plus = mk("+", 3)
    local el, flag = {}, nil
    function el:Get() return value end
    function el:Set(v, silent)
        v = math.clamp(round(tonumber(v) or min, step, min), min, max)
        if v == value then return end
        value = v
        valL.Text = fmtNum(v)
        win:_changed(flag, v)
        if not silent then fire(cb, v) end
    end
    valL.Text = fmtNum(value)
    flag = setupEl(self, o, function() return value end, function(v, s) el:Set(v, s) end, default)
    minus.MouseButton1Click:Connect(function() el:Set(value - step) end)
    plus.MouseButton1Click:Connect(function() el:Set(value + step) end)
    return el
end

-- DROPDOWN --------------------------------------------------------------
function Section:AddDropdown(o)
    local win = self._win
    local cb = opt(o, "Callback", "callback")
    local multi = opt(o, "Multi", "multi") and true or false
    local options = opt(o, "Options", "options", "Values") or {}
    local searchable = opt(o, "Searchable", "searchable")
    local sel = {}
    local d = opt(o, "Default", "default")
    if multi then
        if type(d) == "table" then for _, v in ipairs(d) do table.insert(sel, v) end
        elseif d ~= nil then sel = { d } end
    elseif d ~= nil then sel = { d } end
    local defaultCopy = {}
    for _, v in ipairs(sel) do table.insert(defaultCopy, v) end

    local BW = 130
    local row, top = self:_row(o, BW + 14)
    local btn = new("TextButton", { Parent = top, BackgroundColor3 = C.control, AutoButtonColor = false, Text = "", AnchorPoint = Vector2.new(1, 0.5),
        Position = UDim2.new(1, -4, 0.5, 0), Size = UDim2.fromOffset(BW, IH) })
    corner(btn, 4)
    local txt = lbl(btn, "", 14, C.dim, false, { Size = UDim2.new(1, -24, 1, 0), Position = UDim2.new(0, 8, 0, 0), TextTruncate = Enum.TextTruncate.AtEnd })
    local arrow = lbl(btn, "▾", 12, C.dim, true, { AnchorPoint = Vector2.new(1, 0.5), Position = UDim2.new(1, -7, 0.5, 0), Size = UDim2.fromOffset(12, 12), TextXAlignment = Enum.TextXAlignment.Center })

    local function has(v) for _, s in ipairs(sel) do if s == v then return true end end return false end
    local function display()
        if #sel == 0 then txt.Text = multi and "None" or "Select"; txt.TextColor3 = C.dim
        else
            txt.TextColor3 = C.keyTxt
            txt.Text = multi and table.concat(sel, ", ") or tostring(sel[1])
        end
    end
    display()

    local el, flag = {}, nil
    local function value()
        if multi then
            local c = {}
            for _, v in ipairs(sel) do table.insert(c, v) end
            return c
        end
        return sel[1]
    end
    function el:Get() return value() end
    function el:Set(v, silent)
        sel = {}
        if multi then
            if type(v) == "table" then for _, x in ipairs(v) do table.insert(sel, x) end end
        elseif v ~= nil then sel = { v } end
        display()
        win:_changed(flag, value())
        if not silent then fire(cb, value()) end
    end
    function el:Refresh(list, keep)
        options = list or {}
        if not keep then sel = {}; display() end
    end
    function el:Close() win:_closePopup() end
    flag = setupEl(self, o, value, function(v, s) el:Set(v, s) end, (multi and defaultCopy) or defaultCopy[1])

    function el:Open()
        local n = #options
        local showSearch = searchable or n > 8
        local rows = math.min(n, 6)
        local searchH = showSearch and (IH + 6) or 0
        local height = math.max(rows, 1) * (IH + 2) + searchH + 8
        win:_openPopup(btn, BW, height, function(inner)
            local items = {}
            local scroll = new("ScrollingFrame", { Parent = inner, BackgroundTransparency = 1, Position = UDim2.new(0, 3, 0, searchH + 3),
                Size = UDim2.new(1, -6, 1, -searchH - 6), CanvasSize = UDim2.new(0, 0, 0, 0), AutomaticCanvasSize = Enum.AutomaticSize.Y,
                ScrollBarThickness = 2, ScrollBarImageColor3 = C.scroll, ZIndex = 101, Active = true })
            vlist(scroll, 2)
            local function mark()
                for _, it in ipairs(items) do
                    local on = has(it.v)
                    it.on = on
                    it.label.TextColor3 = on and win._accent or C.dim
                end
            end
            for idx, v in ipairs(options) do
                local it = new("TextButton", { Parent = scroll, BackgroundTransparency = 1, AutoButtonColor = false, Text = "",
                    Size = UDim2.new(1, 0, 0, IH), LayoutOrder = idx, ZIndex = 102 })
                local l = lbl(it, tostring(v), 14, C.dim, false, { Position = UDim2.new(0, 5, 0, 0), Size = UDim2.new(1, -10, 1, 0), ZIndex = 103, TextTruncate = Enum.TextTruncate.AtEnd })
                local rec = { v = v, btn = it, label = l, on = false }
                items[#items + 1] = rec
                it.MouseEnter:Connect(function() if not rec.on then l.TextColor3 = C.hoverTx end end)
                it.MouseLeave:Connect(function() l.TextColor3 = rec.on and win._accent or C.dim end)
                it.MouseButton1Click:Connect(function()
                    if multi then
                        local list = value()
                        local found = false
                        for k, s in ipairs(list) do if s == v then table.remove(list, k) found = true break end end
                        if not found then table.insert(list, v) end
                        el:Set(list)
                        mark()
                    else
                        el:Set(v)
                        win:_closePopup()
                    end
                end)
            end
            mark()
            if showSearch then
                local sb = new("TextBox", { Parent = inner, BackgroundColor3 = C.control, Position = UDim2.new(0, 3, 0, 3), Size = UDim2.new(1, -6, 0, IH),
                    Text = "", PlaceholderText = "Search...", PlaceholderColor3 = C.dim, TextColor3 = C.text, TextSize = 14, FontFace = fonts.reg,
                    ClearTextOnFocus = false, TextXAlignment = Enum.TextXAlignment.Left, ZIndex = 102 })
                corner(sb, 3)
                pad(sb, 6, 0, 6, 0)
                sb:GetPropertyChangedSignal("Text"):Connect(function()
                    local q = string.lower(sb.Text)
                    for _, it in ipairs(items) do
                        it.btn.Visible = (q == "") or (string.find(string.lower(tostring(it.v)), q, 1, true) ~= nil)
                    end
                end)
            end
        end, function() tw(arrow, { Rotation = 0 }, 0.15) end, false)
        tw(arrow, { Rotation = 180 }, 0.15)
    end
    btn.MouseButton1Click:Connect(function()
        if win._popup then win:_closePopup() else el:Open() end
    end)
    return el
end

-- TEXTBOX (label on top, input underneath) ------------------------------
function Section:AddTextbox(o)
    local win = self._win
    local cb = opt(o, "Callback", "callback")
    local value = tostring(opt(o, "Default", "default") or "")
    local default = value
    local numeric = opt(o, "Numeric", "numeric")
    local row, top = self:_row(o, 0)
    local box = new("TextBox", { Parent = row, BackgroundColor3 = C.control, Size = UDim2.new(1, -4, 0, 30), LayoutOrder = 2,
        Text = value, PlaceholderText = opt(o, "Placeholder", "placeholder") or "", PlaceholderColor3 = C.dim,
        TextColor3 = C.dim, TextSize = 14, FontFace = fonts.reg, ClearTextOnFocus = false, TextXAlignment = Enum.TextXAlignment.Left })
    corner(box, 3)
    pad(box, 8, 0, 8, 0)
    box.Focused:Connect(function() tw(box, { TextColor3 = C.text }, 0.2) end)
    local el, flag = {}, nil
    function el:Get() return value end
    function el:Set(v, silent)
        v = tostring(v or "")
        value = v
        box.Text = v
        win:_changed(flag, v)
        if not silent then fire(cb, v) end
    end
    flag = setupEl(self, o, function() return value end, function(v, s) el:Set(v, s) end, default)
    box.FocusLost:Connect(function()
        tw(box, { TextColor3 = C.dim }, 0.2)
        local t = box.Text
        if numeric then
            local n = tonumber(t)
            if not n then box.Text = value return end
            t = tostring(n)
        end
        if t ~= value then
            value = t
            win:_changed(flag, t)
            fire(cb, numeric and tonumber(t) or t)
        end
    end)
    return el
end

-- KEYBIND ---------------------------------------------------------------
-- Callback(key) fires when the key is changed. Pressed(active) fires when the key is used (see Mode).
function Section:AddKeybind(o)
    local win = self._win
    local cb = opt(o, "Callback", "callback")
    local pressed = opt(o, "Pressed", "pressed")
    local key = keyFromName(opt(o, "Default", "default"))
    local default = key
    local mode = opt(o, "Mode", "mode") or "Toggle"
    local active = false
    local row, top = self:_row(o, 80)
    local el, flag = {}, nil
    local bind = { key = key, mode = mode }
    local function setActive(v)
        v = v and true or false
        if v == active then return end
        active = v
        fire(pressed, active)
    end
    bind.flip = function() setActive(not active) end
    bind.set = setActive
    table.insert(win._binds, bind)
    local mflag
    local kb = keyBox(win, top, key, function(k) key = k; bind.key = k; win:_changed(flag, k and k.Name or nil); fire(cb, k) end, mode, function(m)
        mode = m; bind.mode = m
        win:_changed(mflag, m)
        if m == "Always" then setActive(true) end
    end)
    kb.box.Position = UDim2.new(1, -4, 0.5, 0)
    function el:Get() return key end
    function el:IsActive() return active end
    function el:Set(v, silent)
        key = keyFromName(v)
        bind.key = key
        kb.set(key)
        win:_changed(flag, key and key.Name or nil)
        if not silent then fire(cb, key) end
    end
    flag = setupEl(self, o, function() return key and key.Name or nil end, function(v, s) el:Set(v, s) end, default and default.Name or nil)
    mflag = flag .. "_Mode"
    win:_register(mflag, function() return bind.mode end, function(v) if v then bind.mode = v; mode = v; kb.setMode(v) end end, mode)
    if mode == "Always" then setActive(true) end
    return el
end

-- COLOUR PICKER ---------------------------------------------------------
-- Callback(color, alpha)
function Section:AddColorPicker(o)
    local win = self._win
    local cb = opt(o, "Callback", "callback")
    local useAlpha = opt(o, "Alpha", "alpha") and true or false
    local color = opt(o, "Default", "default") or Color3.fromRGB(255, 255, 255)
    local default = color
    local alpha = opt(o, "DefaultAlpha", "defaultalpha") or 1
    local h, s, v = color:ToHSV()
    local row, top = self:_row(o, 30)
    local sw = new("TextButton", { Parent = top, AutoButtonColor = false, Text = "", BackgroundColor3 = color, AnchorPoint = Vector2.new(1, 0.5),
        Position = UDim2.new(1, -4, 0.5, 0), Size = UDim2.fromOffset(16, 16) })
    corner(sw, 4)
    local gloss = new("Frame", { Parent = sw, BackgroundColor3 = rgb(255, 255, 255), Size = UDim2.new(1, 0, 1, 0) })
    corner(gloss, 4)
    new("UIGradient", { Parent = gloss, Rotation = 90, Transparency = NumberSequence.new({ NumberSequenceKeypoint.new(0, 0.85), NumberSequenceKeypoint.new(1, 1) }) })
    local el, flag = {}, nil
    local valBox, svCursor, hueCursor, alphaCursor, svFrame, alphaBar
    local function valueText()
        local r, g, b = math.floor(color.R * 255 + 0.5), math.floor(color.G * 255 + 0.5), math.floor(color.B * 255 + 0.5)
        if useAlpha then return string.format("%d, %d, %d, %.2f", r, g, b, alpha) end
        return string.format("%d, %d, %d", r, g, b)
    end
    local function refresh()
        sw.BackgroundColor3 = color
        if svFrame then svFrame.BackgroundColor3 = Color3.fromHSV(h, 1, 1) end
        if svCursor then svCursor.Position = UDim2.new(s, 0, 1 - v, 0) end
        if hueCursor then hueCursor.Position = UDim2.new(h, 0, 0.5, 0) end
        if alphaCursor then alphaCursor.Position = UDim2.new(alpha, 0, 0.5, 0) end
        if valBox then valBox.Text = valueText() end
    end
    local function apply(c, silent)
        color = c
        refresh()
        win:_changed(flag, c)
        if not silent then fire(cb, c, alpha) end
    end
    function el:Get() return color end
    function el:GetAlpha() return alpha end
    function el:Set(c, silent)
        if type(c) == "table" and c.r then c = Color3.fromRGB(c.r, c.g, c.b) end
        if typeof(c) ~= "Color3" then return end
        h, s, v = c:ToHSV()
        apply(c, silent)
    end
    flag = setupEl(self, o, function() return color end, function(c, sl) el:Set(c, sl) end, default)
    if useAlpha then
        win:_register(flag .. "_Alpha", function() return alpha end, function(a) alpha = math.clamp(tonumber(a) or 1, 0, 1); refresh() end, alpha)
    end
    local page = self._page

    sw.MouseButton1Click:Connect(function()
        if win._popup then win:_closePopup() return end
        win:_openPopup(sw, 166, useAlpha and 197 or 181, function(inner)
            local function guard() page.scroll.ScrollingEnabled = false end
            local function release() page.scroll.ScrollingEnabled = true end

            svFrame = new("Frame", { Parent = inner, BackgroundColor3 = Color3.fromHSV(h, 1, 1), Position = UDim2.new(0, 7, 0, 7), Size = UDim2.new(1, -14, 0, 115), ZIndex = 101 })
            corner(svFrame, 4)
            local white = new("Frame", { Parent = svFrame, BackgroundColor3 = rgb(255, 255, 255), Size = UDim2.new(1, 0, 1, 0), ZIndex = 102 })
            corner(white, 4)
            new("UIGradient", { Parent = white, Transparency = NumberSequence.new({ NumberSequenceKeypoint.new(0, 0), NumberSequenceKeypoint.new(1, 1) }) })
            local black = new("Frame", { Parent = svFrame, BackgroundColor3 = rgb(0, 0, 0), Size = UDim2.new(1, 0, 1, 0), ZIndex = 103 })
            corner(black, 4)
            new("UIGradient", { Parent = black, Rotation = 90, Transparency = NumberSequence.new({ NumberSequenceKeypoint.new(0, 1), NumberSequenceKeypoint.new(1, 0) }) })
            svCursor = new("Frame", { Parent = svFrame, BackgroundTransparency = 1, AnchorPoint = Vector2.new(0.5, 0.5), Size = UDim2.fromOffset(8, 8),
                ZIndex = 105, Position = UDim2.new(s, 0, 1 - v, 0) })
            corner(svCursor, 999)
            stroke(svCursor, rgb(255, 255, 255), 1)
            local svHit = new("TextButton", { Parent = svFrame, BackgroundTransparency = 1, Text = "", Size = UDim2.new(1, 0, 1, 0), ZIndex = 106 })
            win._drag(svHit, guard, function(i)
                local p, sz = svFrame.AbsolutePosition, svFrame.AbsoluteSize
                s = math.clamp((i.Position.X - p.X) / sz.X, 0, 1)
                v = 1 - math.clamp((i.Position.Y - p.Y) / sz.Y, 0, 1)
                apply(Color3.fromHSV(h, s, v))
            end, release)

            local function bar(y, gradient)
                local b = new("Frame", { Parent = inner, BackgroundColor3 = rgb(255, 255, 255), Position = UDim2.new(0, 10, 0, y), Size = UDim2.new(1, -20, 0, 8), ZIndex = 101 })
                corner(b, 6)
                gradient(b)
                local cur = new("Frame", { Parent = b, BackgroundTransparency = 1, AnchorPoint = Vector2.new(0.5, 0.5), Size = UDim2.fromOffset(8, 8), ZIndex = 103 })
                corner(cur, 999)
                stroke(cur, rgb(255, 255, 255), 1)
                local hit = new("TextButton", { Parent = b, BackgroundTransparency = 1, Text = "", Size = UDim2.new(1, 0, 1, 12), Position = UDim2.new(0, 0, 0, -6), ZIndex = 104 })
                return b, cur, hit
            end

            local hueBar, hueHit
            hueBar, hueCursor, hueHit = bar(129, function(b)
                new("UIGradient", { Parent = b, Color = ColorSequence.new({
                    ColorSequenceKeypoint.new(0, rgb(255, 0, 0)), ColorSequenceKeypoint.new(0.17, rgb(255, 255, 0)), ColorSequenceKeypoint.new(0.33, rgb(0, 255, 0)),
                    ColorSequenceKeypoint.new(0.5, rgb(0, 255, 255)), ColorSequenceKeypoint.new(0.67, rgb(0, 0, 255)), ColorSequenceKeypoint.new(0.83, rgb(255, 0, 255)),
                    ColorSequenceKeypoint.new(1, rgb(255, 0, 0)) }) })
            end)
            hueCursor.Position = UDim2.new(h, 0, 0.5, 0)
            local hueHit2 = hueHit
            win._drag(hueHit2, guard, function(i)
                local p, sz = hueBar.AbsolutePosition, hueBar.AbsoluteSize
                h = math.clamp((i.Position.X - p.X) / sz.X, 0, 0.999)
                apply(Color3.fromHSV(h, s, v))
            end, release)

            local nextY = 145
            if useAlpha then
                local aHit
                alphaBar, alphaCursor, aHit = bar(145, function(b)
                    new("UIGradient", { Parent = b, Color = ColorSequence.new(rgb(112, 112, 112), color) })
                end)
                alphaCursor.Position = UDim2.new(alpha, 0, 0.5, 0)
                win._drag(aHit, guard, function(i)
                    local p, sz = alphaBar.AbsolutePosition, alphaBar.AbsoluteSize
                    alpha = math.clamp((i.Position.X - p.X) / sz.X, 0, 1)
                    apply(color)
                end, release)
                nextY = 161
            end

            valBox = new("TextBox", { Parent = inner, BackgroundColor3 = C.control, Position = UDim2.new(0, 8, 0, nextY), Size = UDim2.new(1, -16, 0, 18),
                Text = valueText(), TextColor3 = C.dim, TextSize = 14, FontFace = fonts.reg, ClearTextOnFocus = false, ZIndex = 102 })
            corner(valBox, 3)
            valBox.Focused:Connect(function() valBox.TextColor3 = C.text end)
            valBox.FocusLost:Connect(function()
                valBox.TextColor3 = C.dim
                local nums = {}
                for n in string.gmatch(valBox.Text, "[%d%.]+") do table.insert(nums, tonumber(n)) end
                if #nums >= 3 then
                    if useAlpha and nums[4] then alpha = math.clamp(nums[4], 0, 1) end
                    el:Set(Color3.fromRGB(math.clamp(nums[1], 0, 255), math.clamp(nums[2], 0, 255), math.clamp(nums[3], 0, 255)))
                else
                    valBox.Text = valueText()
                end
            end)
        end, function()
            svFrame, svCursor, hueCursor, alphaCursor, alphaBar, valBox = nil, nil, nil, nil, nil, nil
            page.scroll.ScrollingEnabled = true
        end, false)
    end)
    return el
end

-- PROGRESS --------------------------------------------------------------
function Section:AddProgress(o)
    local win = self._win
    local value = math.clamp(opt(o, "Default", "default", "Value") or 0, 0, 100)
    local row, top = self:_row(o, 60)
    local valL = lbl(top, "", 14, C.dim, true, { AnchorPoint = Vector2.new(1, 0), Position = UDim2.new(1, -4, 0, 0), Size = UDim2.new(0, 56, 1, 0), TextXAlignment = Enum.TextXAlignment.Right })
    local bar = new("Frame", { Parent = row, BackgroundColor3 = C.control, Size = UDim2.new(1, -8, 0, 4), LayoutOrder = 2 })
    bar.Position = UDim2.new(0, 4, 0, 0)
    corner(bar, 999)
    local fill = new("Frame", { Parent = bar, Size = UDim2.new(value / 100, 0, 1, 0) })
    win:_bindAccent(fill, "BackgroundColor3")
    corner(fill, 999)
    valL.Text = math.floor(value) .. "%"
    local el = {}
    function el:Get() return value end
    function el:Set(v)
        value = math.clamp(tonumber(v) or 0, 0, 100)
        tw(fill, { Size = UDim2.new(value / 100, 0, 1, 0) }, 0.25)
        valL.Text = math.floor(value) .. "%"
    end
    return el
end

-- STAT ------------------------------------------------------------------
function Section:AddStat(o)
    local win = self._win
    local value = tostring(opt(o, "Value", "value", "Default") or "-")
    local row, top = self:_row(o, 130)
    local valL = lbl(top, value, 14, C.text, true, { AnchorPoint = Vector2.new(1, 0), Position = UDim2.new(1, -4, 0, 0), Size = UDim2.new(0, 124, 1, 0),
        TextXAlignment = Enum.TextXAlignment.Right, TextTruncate = Enum.TextTruncate.AtEnd })
    if opt(o, "Copy", "copy") then
        local b = new("TextButton", { Parent = top, BackgroundTransparency = 1, Text = "", Size = UDim2.new(1, 0, 1, 0), ZIndex = 2 })
        b.MouseButton1Click:Connect(function()
            setClip(value)
            win:Notify({ Title = "Copied", Content = value, Type = "success", Duration = 2 })
        end)
        win:_bindAccent(valL, "TextColor3")
    end
    local el = {}
    function el:Get() return value end
    function el:Set(v) value = tostring(v); valL.Text = value end
    return el
end

-- TABLE -----------------------------------------------------------------
function Section:AddTable(o)
    local win = self._win
    local cols = opt(o, "Columns", "columns") or { "A" }
    local widths = opt(o, "Widths", "widths")
    local onSel = opt(o, "OnSelect", "Callback")
    local height = opt(o, "Height", "height") or 140
    local frame = new("Frame", { Parent = self._body, BackgroundColor3 = C.bg, Size = UDim2.new(1, -8, 0, height), LayoutOrder = self:_slot(o) })
    frame.Position = UDim2.new(0, 4, 0, 0)
    corner(frame, 4)
    stroke(frame, C.border, 1)
    local function cellW(i) return widths and widths[i] or (1 / #cols) end
    local head = new("Frame", { Parent = frame, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 22) })
    hlist(head, 0)
    for i, c in ipairs(cols) do
        local l = lbl(head, string.upper(tostring(c)), 11, C.dim, true, { Size = UDim2.new(cellW(i), 0, 1, 0), LayoutOrder = i })
        pad(l, 8, 0, 4, 0)
    end
    new("Frame", { Parent = head, BackgroundColor3 = C.line, AnchorPoint = Vector2.new(0, 1), Position = UDim2.new(0, 0, 1, 0), Size = UDim2.new(1, 0, 0, 1) })
    local scroll = new("ScrollingFrame", { Parent = frame, BackgroundTransparency = 1, Position = UDim2.new(0, 0, 0, 23), Size = UDim2.new(1, 0, 1, -23),
        CanvasSize = UDim2.new(0, 0, 0, 0), AutomaticCanvasSize = Enum.AutomaticSize.Y, ScrollBarThickness = 2, ScrollBarImageColor3 = C.scroll, Active = true })
    vlist(scroll, 0)
    local rows, n = {}, 0
    local el = {}
    function el:AddRow(r)
        n = n + 1
        local f = new("TextButton", { Parent = scroll, BackgroundColor3 = C.control, BackgroundTransparency = 1, AutoButtonColor = false, Text = "",
            Size = UDim2.new(1, 0, 0, 22), LayoutOrder = n })
        hlist(f, 0)
        for i = 1, #cols do
            local l = lbl(f, tostring(r[i] == nil and "" or r[i]), 14, C.hoverTx, false, { Size = UDim2.new(cellW(i), 0, 1, 0), LayoutOrder = i, TextTruncate = Enum.TextTruncate.AtEnd })
            pad(l, 8, 0, 4, 0)
        end
        f.MouseEnter:Connect(function() f.BackgroundTransparency = 0.5 end)
        f.MouseLeave:Connect(function() f.BackgroundTransparency = 1 end)
        f.MouseButton1Click:Connect(function() fire(onSel, r) end)
        table.insert(rows, f)
    end
    function el:Clear()
        for _, f in ipairs(rows) do pcall(function() f:Destroy() end) end
        rows, n = {}, 0
    end
    function el:SetRows(list)
        self:Clear()
        for _, r in ipairs(list or {}) do self:AddRow(r) end
    end
    el:SetRows(opt(o, "Rows", "rows"))
    return el
end

-- CONSOLE ---------------------------------------------------------------
function Section:AddConsole(o)
    o = o or {}
    local height = opt(o, "Height", "height") or 120
    local scroll = new("ScrollingFrame", { Parent = self._body, BackgroundColor3 = C.bg, Size = UDim2.new(1, -8, 0, height), LayoutOrder = self:_slot(o),
        CanvasSize = UDim2.new(0, 0, 0, 0), AutomaticCanvasSize = Enum.AutomaticSize.Y, ScrollBarThickness = 2, ScrollBarImageColor3 = C.scroll, Active = true })
    scroll.Position = UDim2.new(0, 4, 0, 0)
    corner(scroll, 4)
    stroke(scroll, C.border, 1)
    vlist(scroll, 1)
    pad(scroll, 8, 6, 8, 6)
    local lines, n = {}, 0
    local colors = { info = C.hoverTx, success = C.good, warning = C.warn, error = C.bad }
    local el = {}
    function el:Log(text, kind)
        n = n + 1
        local col = colors[string.lower(kind or "info")] or C.hoverTx
        local l = lbl(scroll, "[" .. os.date("%H:%M:%S") .. "] " .. tostring(text), 13, col, false, { Size = UDim2.new(1, 0, 0, 0),
            AutomaticSize = Enum.AutomaticSize.Y, TextWrapped = true, LayoutOrder = n, TextYAlignment = Enum.TextYAlignment.Top })
        table.insert(lines, l)
        if #lines > 150 then
            local old = table.remove(lines, 1)
            pcall(function() old:Destroy() end)
        end
        scroll.CanvasPosition = Vector2.new(0, 1e6)
    end
    function el:Clear()
        for _, l in ipairs(lines) do pcall(function() l:Destroy() end) end
        lines = {}
    end
    return el
end

-- THEME GALLERY ---------------------------------------------------------
-- each swatch previews the theme's own surface colour with its accent dot
function Section:AddThemeGallery()
    local win = self._win
    local row = new("Frame", { Parent = self._body, BackgroundTransparency = 1, Size = UDim2.new(1, 0, 0, 0), AutomaticSize = Enum.AutomaticSize.Y, LayoutOrder = self:_slot() })
    new("UIListLayout", { Parent = row, Padding = UDim.new(0, 8), SortOrder = Enum.SortOrder.LayoutOrder, FillDirection = Enum.FillDirection.Horizontal, Wraps = true })
    pad(row, 4, 0, 4, 0)
    local entries = {}
    for i, n in ipairs(THEME_ORDER) do
        local t = THEMES[n]
        local pal = makePalette(t)
        local sz = isMobile and 34 or 28
        local b = new("TextButton", { Parent = row, AutoButtonColor = false, Text = "", LayoutOrder = i, Size = UDim2.fromOffset(sz, sz),
            BackgroundColor3 = Color3.fromRGB(pal.sec2[1], pal.sec2[2], pal.sec2[3]) }, true)
        corner(b, 7)
        local ring = new("UIStroke", { Parent = b, Color = Color3.fromRGB(pal.line[1], pal.line[2], pal.line[3]), Thickness = 1,
            ApplyStrokeMode = Enum.ApplyStrokeMode.Border }, true)
        local dot = new("Frame", { Parent = b, BackgroundColor3 = t.Accent, AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.new(0.5, 0, 0.5, 0),
            Size = UDim2.fromOffset(12, 12) }, true)
        corner(dot, 999)
        b.MouseButton1Click:Connect(function() win:SetTheme(n) end)
        win:_tooltip(b, n)
        entries[#entries + 1] = { name = n, ring = ring, line = Color3.fromRGB(pal.line[1], pal.line[2], pal.line[3]), accent = t.Accent }
    end
    win._updateGallery = function(w)
        for _, e in ipairs(entries) do
            local on = (w._theme == e.name)
            e.ring.Color = on and e.accent or e.line
            e.ring.Thickness = on and 2 or 1
        end
    end
    win:_updateGallery()
end

-- Settings are appended after the caller's own tabs: on the next frame, or on LoadConfig
local origCreate = Auralis.CreateWindow
function Auralis:CreateWindow(opts)
    local W = origCreate(self, opts)
    local built = false
    local function build() if not built then built = true; W:_buildSettings() end end
    local load = W.LoadConfig
    W.LoadConfig = function(w, silent) build(); return load(w, silent) end
    task.defer(function() task.wait(); build() end)
    W.BuildSettings = function() build() end
    return W
end

return Auralis

end)()

local Win = AxiomUI:CreateWindow({
	Name = "Axiom.",
	Suffix = " Snipe",
	Subtitle = "Snipe For Animals",
	Author = "loging2.4",
	Version = "1.0.0",
	Theme = "Lavender",
	ToggleKey = Enum.KeyCode.RightShift,
	Home = false,
	Settings = false,
	Watermark = false,
	Scale = 0.75,
})
local gui = Win

local toggles = {}
local travelButtons = {}
local refreshToggles

local function setSetting(key, value)
	Settings[key] = value == true
	if key == "AutoPlace" and Settings[key] then
		needEquip = true
		pcall(function()
			EggAction:FireServer("Sync")
		end)
	end
	if key == "AutoFreeChest" then
		if Settings[key] then
			freeChest.lastTryAt = -1e9
			freeChest.state = "unknown"
			freeChest.groupCheckAt = 0
		end
	end
	if key == "AutoOfflineClaim" then
		offline.nextAskAt = 0
		offline.nextClaimAt = 0
	end
	if key == "AutoAfkUpgrade" then
		lastAfkUpgradeAt = 0
	end
	if key == "AutoFarmUpgrade" then
		lastFarmUpgradeAt = 0
	end
	if key == "AutoXmasPass" then
		passAttempt.key = nil
		passAttempt.tries = 0
		passAttempt.nextAt = 0
	end
	if key == "AutoClaimTrails" or key == "AutoEquipBestTrail" then
		trailActionAt = 0
	end
	if key == "AutoBuyGun" then
		gunBuyBackoffUntil = 0
	end
	if key == "AutoEquipGun" then
		gunEquipBackoffUntil = 0
	end
	if key == "AutoTrain" then
		if Settings[key] then
			lastAfkTeleportAt = 0
		elseif LocalPlayer:GetAttribute("AfkTraining") == true then
			pcall(function()
				AfkLeave:FireServer()
			end)
		end
	end
	refreshToggles()
end

refreshToggles = function()
	for key, el in pairs(toggles) do
		pcall(function()
			el:Set(Settings[key] == true, true)
		end)
	end
end

local function addToggle(section, key, title, desc)
	local el = section:AddToggle({
		Name = title,
		Description = desc,
		Flag = key,
		Default = false,
		Callback = function(on)
			setSetting(key, on)
		end,
	})
	toggles[key] = el
	return el
end

-- FARM ----------------------------------------------------------------------
Win:AddCategory("Snipe For Animals")
local farmTab = Win:AddTab("Farm", "🌾")
local farmStatus = farmTab:AddSection("Status")
local farmL1 = farmStatus:AddStat({ Name = "Area & Reach", Value = "-" })
local farmL2 = farmStatus:AddStat({ Name = "Target", Value = "-" })
local farmL3 = farmStatus:AddStat({ Name = "Pets / Caught / Cash", Value = "-" })
local farmSec = farmTab:AddSection("Farming")
addToggle(farmSec, "AutoFarm", "Auto Farm", "Park on the scope line")
addToggle(farmSec, "AutoSnipe", "Auto Snipe", "Shoot the highest-value animal in reach")
addToggle(farmSec, "AutoPlace", "Auto Place Best Pets", "Keep the best pets equipped")
addToggle(farmSec, "LuckySnipe", "Lucky Snipe", "Spend Lucky Snipes on shots")
addToggle(farmSec, "IndexHunt", "Index Hunt", "Prefer species not yet unlocked in the Animal Index")
addToggle(farmSec, "MaxZoom", "Max Scope Zoom", "Keep ScopeZoom at the max the scope allows")
farmSec:AddLabel("RightShift hides/shows the window. Turn Auto Farm off to travel elsewhere.")

-- TRAIN ---------------------------------------------------------------------
local trainTab = Win:AddTab("Train", "🏋️")
local trainStatus = trainTab:AddSection("Status")
local trainL1 = trainStatus:AddStat({ Name = "Training", Value = "-" })
local trainL2 = trainStatus:AddStat({ Name = "Points & Next", Value = "-" })
local trainL3 = trainStatus:AddStat({ Name = "Boost & Counts", Value = "-" })
local trainSec = trainTab:AddSection("AFK Training")
addToggle(trainSec, "AutoTrain", "Auto Train", "Park at the AFK training station")
addToggle(trainSec, "AutoBoost", "Auto Boost", "Click the x2 Tap targets while training")
addToggle(trainSec, "AutoAfkUpgrade", "Auto AFK Upgrade", "Buy the next AFK target level when affordable")
trainSec:AddLabel("Training runs while parked. Auto Boost clicks each tap that appears.")

-- GUNS ----------------------------------------------------------------------
local gunTab = Win:AddTab("Guns", "🔫")
local gunStatus = gunTab:AddSection("Status")
local gunL1 = gunStatus:AddStat({ Name = "Equipped", Value = "-" })
local gunL2 = gunStatus:AddStat({ Name = "Best Owned", Value = "-" })
local gunL3 = gunStatus:AddStat({ Name = "Shop Status", Value = "-" })
local gunSec = gunTab:AddSection("Guns")
addToggle(gunSec, "AutoBuyGun", "Auto Buy Best Affordable Gun", "Travel to the shop and buy the best gun you can afford")
addToggle(gunSec, "AutoEquipGun", "Auto Equip Best Owned Gun", "Equip the best gun you already own")
gunSec:AddLabel("Shop trips pause farm parking and walk to the gun pad first.")

-- UPGRADES ------------------------------------------------------------------
local upgTab = Win:AddTab("Upgrades", "⬆️")
local upgStatus = upgTab:AddSection("Status")
local upgL1 = upgStatus:AddStat({ Name = "Farm Level", Value = "-" })
local upgL2 = upgStatus:AddStat({ Name = "Xmas Pass", Value = "-" })
local upgL3 = upgStatus:AddStat({ Name = "Chest / Offline / Ups", Value = "-" })
local upgSec = upgTab:AddSection("Upgrades & Rewards")
addToggle(upgSec, "AutoFarmUpgrade", "Auto Farm Upgrade", "Buy the next fence level when affordable")
addToggle(upgSec, "AutoFreeChest", "Auto Free Chest", "Claim the Free Chest when eligible (group 943135088 required)")
addToggle(upgSec, "AutoOfflineClaim", "Auto Offline Claim", "Claim Welcome Back (offline) earnings when ready")
addToggle(upgSec, "AutoXmasPass", "Auto Xmas Pass Claims", "Claim pass tiers and finished daily / hourly quests")
upgSec:AddLabel("Free Chest needs Roblox group 943135088. The suite fires the claim and surfaces join group.")

-- TRAILS --------------------------------------------------------------------
local trailTab = Win:AddTab("Trails", "✨")
local trailStatus = trailTab:AddSection("Status")
local trailL1 = trailStatus:AddStat({ Name = "Equipped / Trails", Value = "-" })
local trailL2 = trailStatus:AddStat({ Name = "Passive Boosts", Value = "-" })
local trailL3 = trailStatus:AddStat({ Name = "Claimable / Counts", Value = "-" })
local trailSec = trailTab:AddSection("Animal Index Trails")
addToggle(trailSec, "AutoClaimTrails", "Auto Claim Completed Trails", "Claim every finished Animal Index region trail")
addToggle(trailSec, "AutoEquipBestTrail", "Auto Equip Best Trail", "Equip the highest claimed trail")
trailSec:AddLabel("Claimed trails stack passive Cash and Range boosts.")

-- TRAVEL --------------------------------------------------------------------
local travelTab = Win:AddTab("Travel", "🧭")

local function travelTo(cf)
	local ch = LocalPlayer.Character
	if ch and cf then
		pcall(function()
			ch:PivotTo(cf)
		end)
	end
end

local travelTargets = {
	{
		title = "Teleport: Scope Line",
		go = function()
			local pad = getPad()
			if pad then
				travelTo(pad.CFrame * CFrame.new(0, 3.5, 0))
			end
		end,
	},
	{
		title = "Teleport: AFK Training Station",
		go = function()
			local dest = afkStandCFrame()
			if dest then
				travelTo(dest)
			end
		end,
	},
	{
		title = "Teleport: Gun Shop",
		go = function()
			local pad = getGunShopPad()
			if pad then
				travelTo(CFrame.new(pad.Position.X, pad.Position.Y + 3.2, pad.Position.Z))
			end
		end,
	},
	{
		title = "Teleport: My Farm",
		go = function()
			local cf = nil
			if FarmMod then
				local ok, result = pcall(FarmMod.frontOf, LocalPlayer.UserId)
				if ok and typeof(result) == "CFrame" then
					cf = result
				end
			end
			if cf then
				travelTo(cf + Vector3.new(0, 3.5, 0))
			else
				local plot = getFarmPlot()
				if plot then
					local area = plot:GetAttribute("Area")
					local base = typeof(area) == "CFrame" and area or plot:GetPivot()
					travelTo(base + Vector3.new(0, 4, 0))
				end
			end
		end,
	},
	{
		title = "Teleport: Free Chest",
		go = function()
			local spawn = workspace:FindFirstChild("Spawn")
			local chest = spawn and spawn:FindFirstChild("FreeChest")
			if chest and chest:IsA("Model") then
				travelTo(CFrame.new(chest:GetPivot().Position + Vector3.new(0, 4, 4)))
			end
		end,
	},
	{
		title = "Teleport: Spawn",
		go = function()
			local spawnPoint = workspace:FindFirstChildOfClass("SpawnLocation")
			if not spawnPoint then
				local spawn = workspace:FindFirstChild("Spawn")
				spawnPoint = spawn and spawn:FindFirstChildOfClass("SpawnLocation") or nil
			end
			if spawnPoint then
				travelTo(CFrame.new(spawnPoint.Position + Vector3.new(0, 3, 0)))
			end
		end,
	},
}
local travelSec = travelTab:AddSection("One-Click Travel")
for i, item in ipairs(travelTargets) do
	travelButtons[i] = travelSec:AddButton({
		Name = item.title,
		Style = i == 1 and "Accent" or "Default",
		Callback = item.go,
	})
end
travelSec:AddLabel("Auto Farm / Train pull you back while on.")

refreshToggles()

-- UI refresh ----------------------------------------------------------------

local lastUiAt = 0
local function updateUi(now)
	if now - lastUiAt < 0.12 then
		return
	end
	lastUiAt = now

	local money = tonumber(LocalPlayer:GetAttribute("Money")) or 0
	local points = tonumber(LocalPlayer:GetAttribute("ScopePoints")) or 0

	-- farm card
	farmL1:Set(string.format(
		"Area %s | Reach %s",
		stageTextAtEdge(currentEdge),
		type(currentEdge) == "number" and string.format("%.1f", currentEdge) or "-"
	))
	local targetText = "-"
	if currentTarget then
		targetText = string.format("%s ($%s)", currentTarget.name, fmt(currentTarget.cash))
	elseif Settings.AutoSnipe and not Settings.AutoTrain then
		targetText = "searching..."
	end
	farmL2:Set("Target " .. targetText)
	local equippedCount = 0
	local equipped = LocalPlayer:GetAttribute("EquippedPets")
	if type(equipped) == "string" and equipped ~= "" then
		for _ in string.gmatch(equipped, "[^,]+") do
			equippedCount += 1
		end
	end
	local maxEquipped = petState and tonumber(petState.MaxEquipped)
		or (Eggs and Eggs.maxEquipped and Eggs.maxEquipped(LocalPlayer))
		or 8
	farmL3:Set(string.format(
		"Pets %d/%d | +%d caught | $%s",
		equippedCount,
		maxEquipped,
		caughtSession,
		fmt(money)
	))

	-- train card
	local training = LocalPlayer:GetAttribute("AfkTraining") == true
	local afkLvl = tonumber(LocalPlayer:GetAttribute("AfkTargetLevel")) or 1
	local afkEntry = AfkStation and AfkStation.Levels and AfkStation.Levels[afkLvl] or nil
	local nxtAfk = nil
	if AfkStation then
		local ok, result = pcall(AfkStation.after, afkLvl)
		if ok then
			nxtAfk = result
		end
	end
	trainL1:Set(string.format(
		"%s | Lv %d %s",
		training and "ON" or "OFF",
		afkLvl,
		afkEntry and afkEntry.Name or ""
	))
	if nxtAfk and type(nxtAfk.Price) == "number" then
		trainL2:Set(string.format("Pts %d | +1: %s ($%s)", math.floor(points), nxtAfk.Name, fmt(nxtAfk.Price)))
	else
		trainL2:Set(string.format("Pts %d | MAX level", math.floor(points)))
	end
	local boostUntil = tonumber(LocalPlayer:GetAttribute("AfkBoostUntil")) or 0
	local boostLeft = math.max(0, boostUntil - clockNow())
	trainL3:Set(string.format(
		"Boost %s | Taps %d | Ups %d",
		boostLeft > 0 and string.format("%.1fs", boostLeft) or "-",
		boostClicks,
		afkUpgrades
	))

	-- guns card
	if GunShop then
		local owned = GunShop.owned(LocalPlayer)
		local ownedCount = 0
		for _ in pairs(owned) do
			ownedCount += 1
		end
		local gunId = tonumber(LocalPlayer:GetAttribute("GunId")) or 0
		local eq = GunShop.ById[gunId]
		local best = GunShop.best(LocalPlayer)
		gunL1:Set("Equipped " .. (eq and eq.Name or "-"))
		gunL2:Set(string.format(
			"%s | Owned %d/%d",
			best and best.Name or "-",
			ownedCount,
			#GunShop.Guns
		))
		local nb = nextGunToBuy()
		if nb then
			local price = GunShop.price(LocalPlayer, nb)
			gunL3:Set(string.format("Buying %s ($%s) | have $%s", nb.Name, fmt(price), fmt(money)))
		else
			local cheap, cheapPrice = nil, nil
			for _, row in ipairs(GunShop.Guns) do
				local entry = GunShop.ById[row[1]]
				if entry and not owned[entry.Id] and GunShop.onSale(entry) then
					local price = GunShop.price(LocalPlayer, entry)
					if not cheapPrice or price < cheapPrice then
						cheap, cheapPrice = entry, price
					end
				end
			end
			if cheap then
				gunL3:Set(string.format("Next %s $%s (have $%s)", cheap.Name, fmt(cheapPrice), fmt(money)))
			else
				gunL3:Set(string.format("All guns owned | $%s", fmt(money)))
			end
		end
	else
		gunL1:Set("GunShop module unavailable")
		gunL2:Set("-")
		gunL3:Set("-")
	end

	-- upgrades card
	local plot = getFarmPlot()
	local flvl, fmax = 1, 0
	if plot then
		flvl = tonumber(plot:GetAttribute("Level")) or 1
		fmax = tonumber(plot:GetAttribute("MaxLevel")) or 0
	end
	local fprice = FarmMod and FarmMod.Prices[flvl + 1] or nil
	if fmax > 0 and flvl >= fmax then
		upgL1:Set(string.format("Lv %d | MAX", flvl))
	else
		upgL1:Set(string.format(
			"Lv %d/%d | Next $%s",
			flvl,
			fmax,
			type(fprice) == "number" and fmt(fprice) or "?"
		))
	end
	local passData = decodePass()
	if passData then
		local xp = tonumber(passData.XP) or 0
		local tier = math.clamp(math.floor(xp / 500), 0, 50)
		upgL2:Set(string.format("Tier %d/50 | XP %d | Claims %d", tier, xp, passClaims))
	else
		upgL2:Set(string.format("Tier - | Claims %d", passClaims))
	end
	local chestClaimed = LocalPlayer:GetAttribute("FreeChestClaimed") == true or freeChest.state == "claimed"
	local chestText = chestClaimed and "claimed" or (freeChest.state == "needjoin" and "join group" or "ready")
	local offlineText = offline.ready and ("$" .. fmt(offline.amount) .. " ready") or "-"
	upgL3:Set(string.format("Chest %s | Offline %s | Ups %d", chestText, offlineText, farmUpgrades))

	-- trails card
	if AnimalIndex then
		local okc, claimable = pcall(AnimalIndex.claimable, LocalPlayer)
		local claimCount = 0
		local firstName = nil
		if okc and type(claimable) == "table" then
			for _, stage in ipairs(AnimalIndex.stages()) do
				if claimable[stage.Name] and AnimalIndex.Trails[stage.Name] then
					claimCount += 1
					firstName = firstName or AnimalIndex.Trails[stage.Name]
				end
			end
		end
		local okcl, claimed = pcall(AnimalIndex.claimed, LocalPlayer)
		local claimedCount = 0
		if okcl and type(claimed) == "table" then
			for _, stage in ipairs(AnimalIndex.stages()) do
				if AnimalIndex.Trails[stage.Name] and claimed[stage.Name] then
					claimedCount += 1
				end
			end
		end
		local equipped = LocalPlayer:GetAttribute("EquippedTrail")
		local trailName = "-"
		if type(equipped) == "string" and equipped ~= "" then
			trailName = AnimalIndex.Trails[equipped] or equipped
		end
		local okb, cashMult = pcall(AnimalIndex.boost, LocalPlayer, "Cash")
		local okb2, scopeMult = pcall(AnimalIndex.boost, LocalPlayer, "Scope")
		trailL1:Set(string.format("%s | Trails %d", trailName, claimedCount))
		trailL2:Set(string.format(
			"Cash +%d%% | Range +%d%%",
			okb and math.floor((cashMult - 1) * 100 + 0.5) or 0,
			okb2 and math.floor((scopeMult - 1) * 100 + 0.5) or 0
		))
		if claimCount > 0 then
			trailL3:Set(string.format("%d claimable | %s", claimCount, firstName or "?"))
		else
			trailL3:Set(string.format("Claims %d | Equips %d", trailClaims, trailEquips))
		end
	else
		trailL1:Set("AnimalIndex module unavailable")
		trailL2:Set("-")
		trailL3:Set("-")
	end

	local anyOn = false
	for _, value in pairs(Settings) do
		if value == true then
			anyOn = true
			break
		end
	end
	if lastLoopError then
		Win:SetStatus("ERROR")
	else
		Win:SetStatus(anyOn and "ACTIVE" or "IDLE")
	end
end

-- Main loop -----------------------------------------------------------------

local function cleanup()
	if not running then
		return
	end
	running = false
	for _, conn in ipairs(connections) do
		pcall(function()
			conn:Disconnect()
		end)
	end
	table.clear(connections)
	table.clear(clickedTaps)
	if gui then
		pcall(function()
			gui:Destroy()
		end)
	end
	if env.SnipeSuiteCleanup == cleanup then
		env.SnipeSuiteCleanup = nil
	end
	if env.SnipeSuite and env.SnipeSuite.Stop == cleanup then
		env.SnipeSuite = nil
	end
end

env.SnipeSuiteCleanup = cleanup
env.SnipeSuite = {
	Settings = Settings,
	Set = setSetting,
	Stop = cleanup,
	GetState = function()
		return {
			edge = currentEdge,
			target = currentTarget,
			caught = caughtSession,
			shots = shots,
			petState = petState,
			gunBuys = gunBuys,
			gunEquips = gunEquips,
			gunResult = gunResultText,
			gunResultOk = gunResultOk,
			boostClicks = boostClicks,
			afkUpgrades = afkUpgrades,
			farmUpgrades = farmUpgrades,
			passClaims = passClaims,
			passKey = passAttempt.key,
			freeChestState = freeChest.state,
			freeChestAttempts = freeChest.attempts,
			offlineReady = offline.ready,
			offlineClaims = offline.claims,
			trailClaims = trailClaims,
			trailEquips = trailEquips,
			trailLast = trailLastKey,
			error = lastLoopError,
		}
	end,
}

task.spawn(function()
	pcall(function()
		EggAction:FireServer("Sync")
	end)
	lastSyncAt = os.clock()

	while running do
		local now = os.clock()
		local ok, err = pcall(function()
			if Settings.MaxZoom then
				syncZoom()
			end
			if Settings.AutoTrain then
				runAutoTrain(now)
			end
			if Settings.AutoBoost then
				runAutoBoost(now)
			end

			if not Settings.AutoTrain then
				local errand = runGunErrand(now)
				if not errand and Settings.AutoFarm then
					parkCharacter()
				end
				if Settings.AutoSnipe then
					syncZoom()
					currentEdge = getEdge()
					trySnipe(now)
				else
					currentEdge = getEdge()
				end
			end

			if Settings.AutoPlace then
				runAutoPlace(now)
			end
			if Settings.AutoAfkUpgrade then
				runAutoAfkUpgrade(now)
			end
			if Settings.AutoFarmUpgrade then
				runAutoFarmUpgrade(now)
			end
			if Settings.AutoFreeChest then
				runAutoFreeChest(now)
			end
			if Settings.AutoOfflineClaim then
				runAutoOffline(now)
			end
			if Settings.AutoXmasPass then
				runAutoXmasPass(now)
			end
			if Settings.AutoClaimTrails or Settings.AutoEquipBestTrail then
				runAutoTrails(now)
			end

			if now - lastPurgeAt > 3 then
				lastPurgeAt = now
				purgeBlocked(now)
			end
			lastLoopError = nil
			updateUi(now)
		end)
		if not ok then
			lastLoopError = tostring(err)
		end
		task.wait(0.04)
	end
end)
